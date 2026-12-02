module

public import Lynx.Term
public import Lynx.Term.Bitstring.Construction
public import Lynx.Modules.Erlang.erlang.Guards

namespace Erlang.erlang
open Lynx

-- Only list elements may be bytes. A tail is itself iodata, so an integer
-- improper tail is rejected while a binary improper tail is accepted.
private def iodataBytes : Term → Option ByteArray
  | .nil => some ⟨#[]⟩
  | .bitstring bytes last _ => if last = 0 then some bytes else none
  | .cons head tail => do
    let first ← match head with
      | .integer byte =>
        if 0 ≤ byte ∧ byte ≤ 255 then some ⟨#[UInt8.ofNat byte.toNat]⟩ else none
      | _ => iodataBytes head
    let rest ← iodataBytes tail
    pure (first ++ rest)
  | _ => none

/-- Flatten nested byte lists and byte-aligned binaries. Binary tails are valid;
integer tails and unaligned bitstrings raise badarg. -/
public def «iolist_to_binary/1» (value : Term) : Except Exception Term :=
  match iodataBytes value with
  | some bytes => .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))
  | none => .error (.error (.atom "badarg"))

private def iodataSize : Term → Option Nat
  | .nil => some 0
  | .bitstring bytes last _ => if last = 0 then some bytes.size else none
  | .cons head tail => do
    let first ← match head with
      | .integer byte =>
        if 0 ≤ byte ∧ byte ≤ 255 then some 1 else none
      | _ => iodataSize head
    let rest ← iodataSize tail
    pure (first + rest)
  | _ => none

/-- The byte size of an iodata term (nested lists of bytes `0..255` and
byte-aligned binaries, possibly with a binary tail). Unaligned bitstrings,
integer tails, and out-of-range integers raise `badarg`. -/
public def «iolist_size/1» (value : Term) : Except Exception Term :=
  match iodataSize value with
  | some size => .ok (.integer size)
  | none => .error (.error (.atom "badarg"))

-- Elements of a `bitstring_list` may be bytes `0..255`, arbitrary bitstrings,
-- or nested `bitstring_list`s. Tails may be `[]`, arbitrary bitstrings, or
-- further cons cells; integer or other improper tails are rejected.
private def bitstringListBits : Term → Option (List Bool)
  | .nil => some []
  | .bitstring bytes lastBits _ => some (Term.Bitstring.toBits bytes lastBits)
  | .cons head tail =>
    let first := match head with
      | .integer byte =>
        if 0 ≤ byte ∧ byte ≤ 255 then
          some (Term.Bitstring.toBits ⟨#[UInt8.ofNat byte.toNat]⟩ 0)
        else none
      | .nil => some []
      | .bitstring bytes lastBits _ => some (Term.Bitstring.toBits bytes lastBits)
      | .cons h t => bitstringListBits (.cons h t)
      | _ => none
    first.bind fun f => (bitstringListBits tail).map (f ++ ·)
  | _ => none

/-- Flatten a `bitstring_list` (nested lists of bytes `0..255` and bitstrings,
possibly with a bitstring improper tail) into a single bitstring. Unlike
`iolist_to_binary/1`, top-level inputs must be lists (`[]` or `[_ | _]`). -/
public def «list_to_bitstring/1» : Term → Except Exception Term
  | .nil => .ok (Term.Bitstring.ofBits [])
  | .cons head tail =>
    match bitstringListBits (.cons head tail) with
    | some bits => .ok (Term.Bitstring.ofBits bits)
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

/-- The list of Unicode scalar code points of an atom's name. -/
@[expose] public def «atom_to_list/1» : Term → Except Exception Term
  | .atom name => .ok (Term.list (name.toList.map fun char => .integer char.toNat))
  | _ => .error (.error (.atom "badarg"))

/-- Decimal formatting of an arbitrary Erlang integer. -/
@[expose] public def «integer_to_binary/1» : Term → Except Exception Term
  | .integer value => .ok (.bitstring (toString value).toUTF8 0 (Term.Bitstring.valid_aligned _))
  | _ => .error (.error (.atom "badarg"))

private def baseDigit (d : Nat) : UInt8 :=
  UInt8.ofNat (if d < 10 then 48 + d else 55 + d)

private def baseBytes (base : Nat) (hb : 2 ≤ base) (m : Nat) : List UInt8 :=
  if m < base then [baseDigit m]
  else baseBytes base hb (m / base) ++ [baseDigit (m % base)]
decreasing_by exact Nat.div_lt_self (by omega) hb

/-- Formatting of an arbitrary Erlang integer in base `2..36` using uppercase
letters `A`–`Z` for digits `10..35`. Bases outside `2..36` and non-integers
raise `badarg`. -/
public def «integer_to_binary/2» : Term → Term → Except Exception Term
  | .integer value, .integer base =>
    if h : 2 ≤ base ∧ base ≤ 36 then
      let digits := baseBytes base.toNat (by omega) value.natAbs
      let bytes := if value < 0 then 45 :: digits else digits
      .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

/-- The name of an atom as UTF-8, or as Latin-1 when every character fits a byte. -/
@[expose] public def «atom_to_binary/2» : Term → Term → Except Exception Term
  | .atom name, .atom "utf8" | .atom name, .atom "unicode" =>
    .ok (.bitstring name.toUTF8 0 (Term.Bitstring.valid_aligned _))
  | .atom name, .atom "latin1" =>
    if name.toList.all (·.toNat < 256) then
      let bytes := ByteArray.mk (name.toList.map (UInt8.ofNat ·.toNat)).toArray
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned _))
    else .error (.error (.atom "badarg"))
  | _, _ => .error (.error (.atom "badarg"))

@[expose] public def «atom_to_binary/1» (atom : Term) : Except Exception Term :=
  «atom_to_binary/2» atom (.atom "utf8")

/-- The elements of a tuple, in order. -/
@[expose] public def «tuple_to_list/1» : Term → Except Exception Term
  | .tuple elements => .ok (Term.list elements.toList)
  | _ => .error (.error (.atom "badarg"))

/-- Convert a proper list to a tuple preserving element order. Improper lists
and non-lists raise `badarg`. -/
@[expose] public def «list_to_tuple/1» (value : Term) : Except Exception Term :=
  match Term.properList? value with
  | some elements => .ok (.tuple elements.toArray)
  | none => .error (.error (.atom "badarg"))

/-- One UTF-8 character at the head of the bytes, as OTP's `analyze_utf8` accepts it:
continuation bytes in place, and no overlong forms, surrogates, or code points
above U+10FFFF. -/
private def utf8Char : List UInt8 → Option (Char × List UInt8)
  | b0 :: rest =>
    let continues (b : UInt8) := b &&& 0xC0 == 0x80
    let low (b : UInt8) := (b &&& 0x3F).toNat
    if b0 < 0x80 then some (Char.ofNat b0.toNat, rest)
    else if b0 &&& 0xE0 == 0xC0 then
      match rest with
      | b1 :: rest =>
        if continues b1 && 0xC2 ≤ b0 then
          some (Char.ofNat ((b0 &&& 0x1F).toNat * 64 + low b1), rest)
        else none
      | [] => none
    else if b0 &&& 0xF0 == 0xE0 then
      match rest with
      | b1 :: b2 :: rest =>
        if continues b1 && continues b2 && !(b0 == 0xE0 && b1 < 0xA0) &&
            !(b0 &&& 0x0F == 0x0D && b1 &&& 0x20 != 0) then
          some (Char.ofNat ((b0 &&& 0x0F).toNat * 4096 + low b1 * 64 + low b2), rest)
        else none
      | _ => none
    else if b0 &&& 0xF8 == 0xF0 then
      match rest with
      | b1 :: b2 :: b3 :: rest =>
        if continues b1 && continues b2 && continues b3 && !(b0 == 0xF0 && b1 < 0x90) &&
            !(b0 &&& 0x07 > 4 || (b0 &&& 0x07 == 4 && b1 &&& 0x3F > 0x0F)) then
          some (Char.ofNat ((b0 &&& 0x07).toNat * 262144 + low b1 * 4096 + low b2 * 64 + low b3),
            rest)
        else none
      | _ => none
    else none
  | [] => none

/-- The characters of an atom name in UTF-8, after `count` of them, or the error
`binary_to_atom/2` raises: `system_limit` once 255 characters leave bytes behind,
otherwise `badarg` at the first invalid character. Each character consumes a
byte of `fuel` at least. -/
private def utf8AtomChars : Nat → Nat → List UInt8 → Except Exception (List Char)
  | _, _, [] => .ok []
  | 0, _, _ :: _ => .error (.error (.atom "badarg"))
  | fuel + 1, count, bytes =>
    match utf8Char bytes with
    | none => .error (.error (.atom "badarg"))
    | some (char, rest) =>
      if count + 1 = 255 ∧ rest ≠ [] then .error (.error (.atom "system_limit"))
      else (char :: ·) <$> utf8AtomChars fuel (count + 1) rest

/-- The atom named by a binary in an encoding. Atoms hold at most 255 characters,
and UTF-8 names of more than 1020 bytes are rejected before decoding, as OTP's
`erts_atom_put_index` does. -/
public def «binary_to_atom/2» : Term → Term → Except Exception Term
  | .bitstring bytes 0 _, .atom "latin1" =>
    if bytes.size > 255 then .error (.error (.atom "system_limit"))
    else .ok (.atom (String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)))
  | .bitstring bytes 0 _, .atom "utf8" | .bitstring bytes 0 _, .atom "unicode" =>
    if bytes.size > 1020 then .error (.error (.atom "system_limit"))
    else (fun chars => .atom (String.ofList chars)) <$> utf8AtomChars bytes.size 0 bytes.toList
  | _, _ => .error (.error (.atom "badarg"))

@[expose] public def «binary_to_atom/1» (binary : Term) : Except Exception Term :=
  «binary_to_atom/2» binary (.atom "utf8")


private def binaryOfString (text : String) : Term :=
  .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

private def isDigit (byte : UInt8) : Bool := 48 ≤ byte && byte ≤ 57

/-- The value of a nonempty run of decimal digits. -/
private def digitsValue (digits : List UInt8) : Option Nat :=
  if digits.isEmpty || !digits.all isDigit then none
  else some (digits.foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0)

/-- Split an optional leading sign. -/
private def splitSign : List UInt8 → Bool × List UInt8
  | 45 :: rest => (true, rest)
  | 43 :: rest => (false, rest)
  | bytes => (false, bytes)

/-- An optionally signed decimal integer, without whitespace or underscores. -/
public def «binary_to_integer/1» : Term → Except Exception Term
  | .bitstring bytes 0 _ =>
    let (negative, digits) := splitSign bytes.toList
    match digitsValue digits with
    | some value => .ok (.integer (if negative then -(value : Int) else value))
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

private def byteList? : Term → Option (List UInt8)
  | .nil => some []
  | .cons (.integer byte) tail =>
    if 0 ≤ byte ∧ byte ≤ 255 then (UInt8.ofNat byte.toNat :: ·) <$> byteList? tail
    else none
  | _ => none

/-- An optionally signed decimal integer from a proper list of ASCII byte code
points (`0..255`), without whitespace, underscores, or out-of-byte code points. -/
public def «list_to_integer/1» (value : Term) : Except Exception Term :=
  match byteList? value with
  | some bytes =>
    let (negative, digits) := splitSign bytes
    match digitsValue digits with
    | some parsed => .ok (.integer (if negative then -(parsed : Int) else parsed))
    | none => .error (.error (.atom "badarg"))
  | none => .error (.error (.atom "badarg"))

/-! The bytes of `ByteArray.toList`, defined by an index loop, are those of its array. -/

private theorem toList_loop (bs : ByteArray) (i : Nat) (r : List UInt8) :
    ByteArray.toList.loop bs i r = r.reverse ++ bs.data.toList.drop i := by
  induction i, r using ByteArray.toList.loop.induct bs with
  | case1 i r h ih =>
    rw [ByteArray.toList.loop, ite_eq_left h, ih]
    have hi : i < bs.data.size := h
    have hd : i < bs.data.toList.length := by rw [Array.length_toList]; exact hi
    rw [List.drop_eq_getElem_cons hd]
    simp [ByteArray.get!, getElem!_pos bs.data i hi]
  | case2 i r h =>
    rw [ByteArray.toList.loop, ite_eq_right h]
    have : bs.data.toList.length ≤ i := by
      rw [Array.length_toList]; exact Nat.le_of_not_lt h
    rw [List.drop_eq_nil_of_le this, List.append_nil]

private theorem toList_eq_data (bs : ByteArray) : bs.toList = bs.data.toList := by
  rw [ByteArray.toList, toList_loop]; simp

private theorem utf8AtomChars_ascii : ∀ (fuel count : Nat) (bytes : List UInt8), bytes.length ≤ fuel →
    count + bytes.length ≤ 255 → (∀ b ∈ bytes, b < 0x80) →
    utf8AtomChars fuel count bytes = .ok (bytes.map fun b => Char.ofNat b.toNat)
  | _, _, [], _, _, _ => by simp [utf8AtomChars]
  | 0, _, _ :: _, fits, _, _ => by simp at fits
  | fuel + 1, count, b :: rest, fits, short, ascii => by
    have head : b < 0x80 := ascii b (by simp)
    have tail := utf8AtomChars_ascii fuel (count + 1) rest (by simp at fits; omega)
      (by simp at short; omega) (fun c mc => ascii c (by simp [mc]))
    have limit : ¬(count = 254 ∧ ¬rest = []) := by
      rintro ⟨e, ne⟩
      cases rest with
      | nil => exact ne rfl
      | cons _ _ => simp at short; omega
    simp [utf8AtomChars, utf8Char, head, limit, tail]
    rfl

/-- ASCII binaries of at most 255 bytes name the atom of their characters. -/
public theorem binary_to_atom_ascii (bytes : List UInt8) (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0)
    (short : bytes.length ≤ 255) (ascii : ∀ b ∈ bytes, b < 0x80) :
    «binary_to_atom/1» (.bitstring ⟨bytes.toArray⟩ 0 valid) =
      .ok (.atom (String.ofList (bytes.map fun b => Char.ofNat b.toNat))) := by
  have size : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
  have chars := utf8AtomChars_ascii bytes.length 0 bytes (Nat.le_refl _) (by omega) ascii
  simp only [«binary_to_atom/1», «binary_to_atom/2», size, show ¬bytes.length > 1020 by omega,
    ↓reduceIte, toList_eq_data]
  simp [chars]
  rfl

/-- ASCII digits of a natural number, most significant first. -/
private def decimalBytes (m : Nat) : List UInt8 :=
  if m < 10 then [UInt8.ofNat (48 + m)] else decimalBytes (m / 10) ++ [UInt8.ofNat (48 + m % 10)]
decreasing_by omega

private theorem digitChar_bytes (d : Nat) (h : d < 10) :
    String.utf8EncodeChar d.digitChar = [UInt8.ofNat (48 + d)] := by
  have hc : d.digitChar.val.toNat = 48 + d := Nat.toNat_digitChar_of_lt_ten h
  have small : 48 + d ≤ 127 := by omega
  simp only [String.utf8EncodeChar, hc, small, ite_true]

private theorem toDigits_utf8Encode (m : Nat) :
    (Nat.toDigits 10 m).utf8Encode = (decimalBytes m).toByteArray := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [Nat.toDigits_eq_ite (by decide), decimalBytes]
    split
    · simp [List.utf8Encode_singleton, digitChar_bytes m ‹_›]
    · rw [List.utf8Encode_append, ih (m / 10) (by omega), List.utf8Encode_singleton,
        digitChar_bytes (m % 10) (Nat.mod_lt _ (by decide))]
      simp [List.toByteArray_append]

private theorem decimalBytes_value (m : Nat) :
    (decimalBytes m).foldl (fun value byte => value * 10 + (byte.toNat - 48)) 0 = m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · simp [UInt8.toNat_ofNat]; omega
    · rw [List.foldl_append, ih (m / 10) (by omega)]
      simp [UInt8.toNat_ofNat]
      have := Nat.mod_lt m (show 10 > 0 by decide)
      omega

private theorem decimalBytes_digits (m : Nat) : ∀ byte ∈ decimalBytes m, isDigit byte = true := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · simp [isDigit]; constructor <;> (apply UInt8.le_iff_toNat_le.mpr; simp [UInt8.toNat_ofNat]; omega)
    · intro byte mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact ih (m / 10) (by omega) byte mem
      · have := Nat.mod_lt m (show 10 > 0 by decide)
        simp [isDigit]; constructor <;> (apply UInt8.le_iff_toNat_le.mpr; simp [UInt8.toNat_ofNat]; omega)

private theorem decimalBytes_ne_nil (m : Nat) : decimalBytes m ≠ [] := by
  rw [decimalBytes]; split <;> simp

private theorem splitSign_decimalBytes (m : Nat) : splitSign (decimalBytes m) = (false, decimalBytes m) := by
  match h : decimalBytes m with
  | [] => exact absurd h (decimalBytes_ne_nil m)
  | byte :: rest =>
    have digit := decimalBytes_digits m byte (by simp [h])
    unfold splitSign
    split
    · rename_i r eq; cases eq; simp [isDigit] at digit
    · rename_i r eq; cases eq; simp [isDigit] at digit
    · rfl

private theorem digitsValue_decimalBytes (m : Nat) : digitsValue (decimalBytes m) = some m := by
  have nonempty := decimalBytes_ne_nil m
  have digits := decimalBytes_digits m
  have empty : (decimalBytes m).isEmpty = false := by cases h : decimalBytes m <;> simp_all
  simp [digitsValue, empty, List.all_eq_true.mpr digits, decimalBytes_value]

private theorem repr_bytes (m : Nat) : (Nat.repr m).toByteArray = (decimalBytes m).toByteArray := by
  rw [Nat.repr_eq_ofList_toDigits, String.toByteArray_ofList, toDigits_utf8Encode]

/-- `binary_to_integer/1` reads back the decimal text of `integer_to_binary/1`. -/
public theorem binary_to_integer_integer_to_binary (n : Int) :
    («integer_to_binary/1» (.integer n) >>= «binary_to_integer/1») = .ok (.integer n) := by
  simp only [«integer_to_binary/1», Except.ok_bind, «binary_to_integer/1», String.toUTF8_eq_toByteArray,
    Int.toString_eq_repr, Int.repr_eq_ite]
  by_cases nonneg : 0 ≤ n
  · have bytes : n.toNat.repr.toByteArray.toList = decimalBytes n.toNat := by
      rw [repr_bytes, toList_eq_data, List.toList_data_toByteArray]
    simp only [nonneg, ite_true, bytes, splitSign_decimalBytes, digitsValue_decimalBytes]
    simp; omega
  · have bytes : ("-" ++ (-n).toNat.repr).toByteArray.toList = 45 :: decimalBytes (-n).toNat := by
      rw [String.toByteArray_append, repr_bytes, toList_eq_data]
      simp [ByteArray.data_append]
      rfl
    simp only [nonneg, ite_false, bytes, splitSign, digitsValue_decimalBytes]
    simp; omega

private theorem decimalBytes_head (m : Nat) (positive : 0 < m) :
    ∃ first rest, decimalBytes m = first :: rest ∧ 49 ≤ first.toNat ∧ first.toNat ≤ 57 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [decimalBytes]
    split
    · exact ⟨_, _, rfl, by simp [UInt8.toNat_ofNat]; omega, by simp [UInt8.toNat_ofNat]; omega⟩
    · obtain ⟨first, rest, eq, low, high⟩ := ih (m / 10) (by omega) (by omega)
      exact ⟨first, rest ++ [UInt8.ofNat (48 + m % 10)], by simp [eq], low, high⟩

private theorem decimalBytes_zero : decimalBytes 0 = [48] := by
  rw [decimalBytes]; simp

private theorem bytes_of_toList (bytes : ByteArray) (list : List UInt8) (h : bytes.toList = list) :
    bytes = ⟨list.toArray⟩ := by
  rw [toList_eq_data] at h
  cases bytes with
  | mk data => simp only at h; rw [← h]

/-- The text of `integer_to_binary/1` is an optional minus sign followed by decimal
digits, which start with zero only for zero. -/
public theorem integer_to_binary_decimal (n : Int) :
    ∃ (first : UInt8) (rest : List UInt8),
      «integer_to_binary/1» (.integer n) =
        .ok (.bitstring ⟨((if n < 0 then [45] else []) ++ first :: rest).toArray⟩ 0
          (Term.Bitstring.valid_aligned _)) ∧
      (∀ d ∈ first :: rest, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (first.toNat = 48 → n = 0 ∧ rest = []) := by
  have bounds (byte : UInt8) (digit : isDigit byte = true) : 48 ≤ byte.toNat ∧ byte.toNat ≤ 57 := by
    simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at digit
    exact ⟨UInt8.le_iff_toNat_le.mp digit.1, UInt8.le_iff_toNat_le.mp digit.2⟩
  have repr (m : Nat) : m.repr.toByteArray.toList = decimalBytes m := by
    rw [repr_bytes, toList_eq_data, List.toList_data_toByteArray]
  -- A positive magnitude has a leading digit other than zero.
  have positive (m : Nat) (sign : List UInt8) (text : ByteArray) (zero : 0 < m)
      (eq : text.toList = sign ++ decimalBytes m) :
      ∃ (first : UInt8) (rest : List UInt8), text = ⟨(sign ++ first :: rest).toArray⟩ ∧
        (∀ d ∈ first :: rest, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧ 49 ≤ first.toNat := by
    obtain ⟨first, rest, digits, low, _⟩ := decimalBytes_head m zero
    refine ⟨first, rest, bytes_of_toList _ _ (by rw [eq, digits]), ?_, low⟩
    intro d mem
    exact bounds d (decimalBytes_digits m d (by rw [digits]; exact mem))
  have congr (a b : ByteArray) (same : a = b) (va : Term.Bitstring.Valid a 0)
      (vb : Term.Bitstring.Valid b 0) : Term.bitstring a 0 va = Term.bitstring b 0 vb := by
    subst same; rfl
  simp only [«integer_to_binary/1», String.toUTF8_eq_toByteArray, Int.toString_eq_repr,
    Int.repr_eq_ite]
  by_cases nonneg : 0 ≤ n
  · simp only [nonneg, ite_true, show ¬n < 0 by omega, ite_false, List.nil_append]
    by_cases zero : n.toNat = 0
    · have text := bytes_of_toList n.toNat.repr.toByteArray [48] (by rw [repr, zero, decimalBytes_zero])
      exact ⟨48, [], congrArg Except.ok (congr _ _ text _ _), by simp, fun _ => ⟨by omega, rfl⟩⟩
    · obtain ⟨first, rest, text, digits, low⟩ :=
        positive n.toNat [] n.toNat.repr.toByteArray (by omega) (by rw [repr]; rfl)
      exact ⟨first, rest, congrArg Except.ok (congr _ _ text _ _), digits, fun h => by omega⟩
  · simp only [nonneg, ite_false, show n < 0 by omega, ite_true]
    have sign : ("-" : String).toByteArray.data.toList = [45] := by decide
    obtain ⟨first, rest, text, digits, low⟩ :=
      positive (-n).toNat [45] ("-" ++ (-n).toNat.repr).toByteArray (by omega) (by
        rw [String.toByteArray_append, toList_eq_data, ByteArray.data_append, Array.toList_append,
          sign, ← toList_eq_data, repr])
    exact ⟨first, rest, congrArg Except.ok (congr _ _ text _ _), digits, fun h => by omega⟩

/-- Erlang float syntax: a signed mantissa with digits on both sides of the
point and an optional signed exponent. Returns the sign, the digits as an
integer, and the decimal exponent applied to them. -/
private def parseFloat (bytes : List UInt8) : Option (Bool × Nat × Int) := do
  let (negative, rest) := splitSign bytes
  let (whole, rest) := rest.span isDigit
  let rest ← match rest with
    | 46 :: rest => some rest
    | _ => none
  let (fraction, rest) := rest.span isDigit
  let mantissa ← digitsValue (whole ++ fraction)
  if fraction.isEmpty || whole.isEmpty then none
  let exponent : Int ← match rest with
    | [] => some 0
    | marker :: rest =>
      if marker == 101 || marker == 69 then
        let (exponentNegative, digits) := splitSign rest
        let value ← digitsValue digits
        some (if exponentNegative then -(value : Int) else value)
      else none
  pure (negative, mantissa, exponent - fraction.length)

/-- Parse an Erlang float, rounding to the nearest binary64 value. Results that
overflow binary64 raise `badarg`. -/
public def «binary_to_float/1» : Term → Except Exception Term
  | .bitstring bytes 0 _ =>
    match parseFloat bytes.toList with
    | some (negative, mantissa, exponent) =>
      match Term.FiniteFloat.ofScientific negative mantissa exponent with
      | some value => .ok (.float value)
      | none => .error (.error (.atom "badarg"))
    | none => .error (.error (.atom "badarg"))
  | _ => .error (.error (.atom "badarg"))

private def powerOfTen (exponent : Int) : Rat :=
  if exponent < 0 then 1 / ((10 : Rat) ^ exponent.natAbs) else (10 : Rat) ^ exponent.toNat

/-- The decimal exponent `e` with `10 ^ e ≤ magnitude < 10 ^ (e + 1)`, for a
positive magnitude. Binary64 magnitudes lie within `10 ^ -324` and `10 ^ 309`. -/
private def decimalExponent (magnitude : Rat) : Int := Id.run do
  let mut exponent : Int := -324
  for _ in [0:634] do
    if powerOfTen (exponent + 1) ≤ magnitude then exponent := exponent + 1
  return exponent

/-- How far digits lie from the scaled value. -/
private def distance (scaled : Rat) (digits : Nat) : Rat :=
  let difference := (digits : Rat) - scaled
  if difference < 0 then -difference else difference

/-- Whether `low` is nearer to the scaled value than `high`, or as near and even. -/
private def nearer (scaled : Rat) (low high : Nat) : Bool :=
  distance scaled low < distance scaled high ||
    (distance scaled low == distance scaled high && low % 2 == 0)

/-- The digits of `count` significant figures that round back to the positive
value, preferring the candidate nearest to it and then an even one. -/
private def candidateDigits (positive : Term.FiniteFloat) (exponent : Int) (count : Nat) :
    Option (Nat × Int) :=
  let shift := exponent - count + 1
  let scaled := positive.magnitude / powerOfTen shift
  let lower := scaled.floor.toNat
  let candidates := [lower, lower + 1].filter fun digits =>
    digits ≠ 0 && Term.FiniteFloat.ofScientific false digits shift == some positive
  match candidates with
  | [digits] => some (digits, shift)
  | [low, high] => some (if nearer scaled low high then low else high, shift)
  | _ => none

/-- The exact decimal value of a positive float: its significand times a power of
two, written with a power of ten. -/
private def exactDigits (value : Term.FiniteFloat) : Nat × Int :=
  let (significand, exponent) : Nat × Int :=
    if value.exponent.val = 0 then (value.fraction.val, -1074)
    else (2 ^ 52 + value.fraction.val, (value.exponent.val : Int) - 1075)
  if 0 ≤ exponent then (significand * 2 ^ exponent.toNat, 0)
  else (significand * 5 ^ (-exponent).toNat, exponent)

/-- The shortest digits `d` and exponent `k` such that `d * 10 ^ k` rounds back
to the positive value. Seventeen significant digits always suffice; the exact
decimal value only stands behind them. -/
private def shortestDigits (value : Term.FiniteFloat) : Nat × Int :=
  let positive := { value with negative := false }
  let exponent := decimalExponent value.magnitude
  ((List.range' 1 17).findSome? (candidateDigits positive exponent)).getD (exactDigits value)

/-- Remove up to `fuel` trailing zeros, raising the exponent accordingly. -/
private def stripZeros : Nat → Nat → Int → Nat × Int
  | 0, digits, exponent => (digits, exponent)
  | fuel + 1, digits, exponent =>
    if digits ≠ 0 && digits % 10 == 0 then stripZeros fuel (digits / 10) (exponent + 1)
    else (digits, exponent)

/-- The ASCII text of an integer. -/
private def intBytes (value : Int) : List UInt8 :=
  if value < 0 then 45 :: decimalBytes value.natAbs else decimalBytes value.toNat

/-- `float_to_binary(Float, [short])`: the shortest round-tripping digits in
fixed or scientific notation, whichever is shorter, preferring fixed on ties.
Magnitudes from `2 ^ 53`, where binary64 stops representing every integer,
always use scientific notation. -/
private def shortBytes (value : Term.FiniteFloat) : List UInt8 :=
  let sign : List UInt8 := if value.negative then [45] else []
  if value.magnitude == 0 then sign ++ [48, 46, 48] else
    let (digits, shift) := shortestDigits value
    let (digits, shift) := stripZeros 20 digits shift
    let text := decimalBytes digits
    let count := text.length
    let point : Int := count + shift
    let fixed :=
      if point ≤ 0 then 48 :: 46 :: (List.replicate point.natAbs 48 ++ text)
      else if point < count then text.take point.toNat ++ 46 :: text.drop point.toNat
      else text ++ List.replicate (point.toNat - count) 48 ++ [46, 48]
    let rest := text.drop 1
    let scientific :=
      text.take 1 ++ 46 :: ((if rest.isEmpty then [48] else rest) ++ 101 :: intBytes (point - 1))
    let exact := value.magnitude < (2 : Rat) ^ 53
    sign ++ if exact && fixed.length ≤ scientific.length then fixed else scientific

/-- Only the `[short]` option is modeled; other options raise `badarg`. -/
public def «float_to_binary/2» : Term → Term → Except Exception Term
  | .float value, .cons (.atom "short") .nil =>
    .ok (.bitstring ⟨(shortBytes value).toArray⟩ 0 (Term.Bitstring.valid_aligned _))
  | _, _ => .error (.error (.atom "badarg"))

/-! Reading back the text of `float_to_binary/2`. -/

private abbrev digitStep (value : Nat) (byte : UInt8) : Nat := value * 10 + (byte.toNat - 48)

private theorem foldl_digitStep (l : List UInt8) (start : Nat) :
    l.foldl digitStep start = start * 10 ^ l.length + l.foldl digitStep 0 := by
  induction l generalizing start with
  | nil => simp
  | cons b l ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih, ih (digitStep 0 b)]
    simp only [digitStep, Nat.pow_succ]
    rw [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm 10, Nat.add_assoc]
    simp

private theorem foldl_digitStep_append (l r : List UInt8) :
    (l ++ r).foldl digitStep 0 = l.foldl digitStep 0 * 10 ^ r.length + r.foldl digitStep 0 := by
  rw [List.foldl_append, foldl_digitStep]

private theorem foldl_digitStep_zeros (n : Nat) : (List.replicate n (48 : UInt8)).foldl digitStep 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.foldl_cons, foldl_digitStep, ih]
    have : digitStep 0 48 = 0 := rfl
    simp [this]

private theorem decimalBytes_value' (m : Nat) : (decimalBytes m).foldl digitStep 0 = m :=
  decimalBytes_value m

private theorem isDigit_48 : isDigit 48 = true := rfl

private theorem isDigit_zeros (n : Nat) : ∀ b ∈ List.replicate n (48 : UInt8), isDigit b = true := by
  intro b mem
  rw [List.eq_of_mem_replicate mem]
  rfl

private theorem digitsValue_eq {l : List UInt8} (ne : l ≠ []) (digits : ∀ b ∈ l, isDigit b = true) :
    digitsValue l = some (l.foldl digitStep 0) := by
  have empty : l.isEmpty = false := by cases l <;> simp_all
  simp [digitsValue, empty, List.all_eq_true.mpr digits]

private theorem span_digits {l : List UInt8} (digits : ∀ b ∈ l, isDigit b = true) (rest : List UInt8)
    (stop : ∀ b r, rest = b :: r → isDigit b = false) :
    (l ++ rest).span isDigit = (l, rest) := by
  suffices loop : ∀ acc, List.span.loop isDigit (l ++ rest) acc = (acc.reverse ++ l, rest) by
    unfold List.span
    simpa using loop []
  induction l with
  | nil =>
    intro acc
    cases rest with
    | nil => simp [List.span.loop]
    | cons b r => simp [List.span.loop, stop b r rfl]
  | cons b l ih =>
    intro acc
    have hb := digits b (by simp)
    simp only [List.cons_append, List.span.loop, hb]
    rw [ih (fun x mem => digits x (by simp [mem]))]
    simp

private theorem splitSign_intBytes (k : Int) :
    splitSign (intBytes k) = (decide (k < 0), decimalBytes k.natAbs) := by
  unfold intBytes
  by_cases neg : k < 0
  · simp [neg, splitSign]
  · simp only [neg, ite_false, splitSign_decimalBytes, decide_false]
    congr 2
    omega

/-- The parts of a float's text: a signed whole part, a point, a fraction, and an
optional exponent. -/
private theorem parseFloat_parts (negative : Bool) {whole fraction tail : List UInt8} {e : Int}
    (wne : whole ≠ []) (wd : ∀ b ∈ whole, isDigit b = true) (fne : fraction ≠ [])
    (fd : ∀ b ∈ fraction, isDigit b = true)
    (tl : (tail = [] ∧ e = 0) ∨ ∃ k, tail = 101 :: intBytes k ∧ e = k) :
    parseFloat ((if negative then [45] else []) ++ (whole ++ 46 :: (fraction ++ tail))) =
      some (negative, (whole ++ fraction).foldl digitStep 0, e - fraction.length) := by
  have sign : splitSign ((if negative then [45] else []) ++ (whole ++ 46 :: (fraction ++ tail))) =
      (negative, whole ++ 46 :: (fraction ++ tail)) := by
    cases negative
    · obtain ⟨b, w, rfl⟩ := List.exists_cons_of_ne_nil wne
      have hb := wd b (by simp)
      simp only [Bool.false_eq_true, ite_false, List.nil_append, List.cons_append]
      unfold splitSign
      split
      · rename_i r eq; cases eq; simp [isDigit] at hb
      · rename_i r eq; cases eq; simp [isDigit] at hb
      · rfl
    · rfl
  have wholeSpan := span_digits wd (46 :: (fraction ++ tail)) (by intro b r h; cases h; rfl)
  have fractionSpan := span_digits fd tail (by
    intro b r h
    rcases tl with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · cases h
    · cases h; rfl)
  have value := digitsValue_eq (l := whole ++ fraction) (by simp [wne])
    (by intro b mem; simp only [List.mem_append] at mem; rcases mem with m | m
        · exact wd b m
        · exact fd b m)
  have wEmpty : whole.isEmpty = false := by cases whole <;> simp_all
  rcases tl with ⟨rfl, rfl⟩ | ⟨k, rfl, rfl⟩
  · rw [List.append_nil] at fractionSpan
    simp only [List.append_nil] at sign wholeSpan ⊢
    simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne]
  · simp [parseFloat, sign, wholeSpan, fractionSpan, value, wEmpty, fne, splitSign_intBytes,
      digitsValue_decimalBytes]
    split <;> omega

private theorem ten_zpow_add (a b : Int) : (10 : Rat) ^ (a + b) = 10 ^ a * 10 ^ b :=
  Rat.zpow_add (by decide) a b

private theorem scale_ten (d j : Nat) (s : Int) :
    ((d * 10 ^ j : Nat) : Rat) * 10 ^ (s - j) = d * 10 ^ s := by
  have : s = (s - j) + (j : Int) := by omega
  conv => rhs; rw [this, ten_zpow_add, Rat.zpow_natCast]
  rw [Rat.natCast_mul, Rat.natCast_pow]
  grind

private theorem stripZeros_value (fuel d : Nat) (e : Int) :
    ((stripZeros fuel d e).1 : Rat) * 10 ^ (stripZeros fuel d e).2 = d * 10 ^ e ∧
      (d ≠ 0 → (stripZeros fuel d e).1 ≠ 0) := by
  induction fuel generalizing d e with
  | zero => exact ⟨rfl, id⟩
  | succ fuel ih =>
    simp only [stripZeros]
    by_cases strip : (d ≠ 0 && d % 10 == 0) = true
    · rw [ite_eq_left strip]
      simp only [Bool.and_eq_true, ne_eq, decide_eq_true_eq, beq_iff_eq] at strip
      obtain ⟨value, nonzero⟩ := ih (d / 10) (e + 1)
      refine ⟨?_, fun _ => nonzero (by omega)⟩
      rw [value]
      have := scale_ten (d / 10) 1 (e + 1)
      rw [show d / 10 * 10 ^ 1 = d by omega, show e + 1 - ((1 : Nat) : Int) = e by omega] at this
      exact this.symm
    · rw [ite_eq_right strip]
      exact ⟨rfl, id⟩

private theorem candidateDigits_spec {positive : Term.FiniteFloat} {exponent : Int} {count d : Nat}
    {s : Int} (h : candidateDigits positive exponent count = some (d, s)) :
    d ≠ 0 ∧ Term.FiniteFloat.ofScientific false d s = some positive := by
  unfold candidateDigits at h
  simp only at h
  generalize hc : List.filter _ _ = candidates at h
  have mem : ∀ x ∈ candidates, x ≠ 0 ∧ Term.FiniteFloat.ofScientific false x
      (exponent - count + 1) = some positive := by
    intro x m
    rw [← hc, List.mem_filter] at m
    simpa using m.2
  split at h
  · cases h; exact mem _ (by simp)
  · cases h
    split <;> exact mem _ (by simp)
  · cases h

private theorem exactDigits_spec (value : Term.FiniteFloat) (nonzero : value.magnitude ≠ 0) :
    (exactDigits value).1 ≠ 0 ∧
      ((exactDigits value).1 : Rat) * 10 ^ (exactDigits value).2 = value.magnitude := by
  -- The significand times a power of two, written in decimal.
  have decimal (sig : Nat) (e : Int) (pos : sig ≠ 0) :
      (if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).1 ≠ 0 ∧
        (((if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).1 : Nat) :
          Rat) * 10 ^ (if 0 ≤ e then (sig * 2 ^ e.toNat, (0 : Int)) else (sig * 5 ^ (-e).toNat, e)).2 =
          (sig : Rat) * 2 ^ e := by
    by_cases nonneg : 0 ≤ e
    · simp only [nonneg, ite_true]
      refine ⟨Nat.mul_ne_zero pos (by simp), ?_⟩
      rw [Rat.zpow_zero, Rat.mul_one, Rat.natCast_mul, Rat.natCast_pow,
        show e = ((e.toNat : Nat) : Int) by omega, Rat.zpow_natCast]
      simp
      rw [show (max e 0).toNat = e.toNat by omega]
    · simp only [nonneg, ite_false]
      refine ⟨Nat.mul_ne_zero pos (by simp), ?_⟩
      have k : e = -(((-e).toNat : Nat) : Int) := by omega
      generalize (-e).toNat = n at k
      subst k
      have ten : (10 : Rat) ^ n = 5 ^ n * 2 ^ n := by
        have nat : (10 : Nat) ^ n = 5 ^ n * 2 ^ n := by rw [← Nat.mul_pow]
        have := congrArg (fun x : Nat => (x : Rat)) nat
        simpa [Rat.natCast_mul, Rat.natCast_pow] using this
      have p5 : (0 : Rat) < 5 ^ n := Rat.pow_pos (by decide)
      have c5 : ((5 : Nat) : Rat) = 5 := rfl
      rw [Rat.zpow_neg, Rat.zpow_neg, Rat.zpow_natCast, Rat.zpow_natCast, Rat.natCast_mul,
        Rat.natCast_pow, c5, ten, Rat.inv_mul_rev, Rat.mul_assoc]
      congr 1
      rw [Rat.mul_comm ((2 : Rat) ^ n)⁻¹, ← Rat.mul_assoc, Rat.mul_inv_cancel _ (Rat.ne_of_gt p5),
        Rat.one_mul]
  unfold exactDigits
  unfold Term.FiniteFloat.magnitude at nonzero ⊢
  by_cases e0 : value.exponent.val = 0
  · have f0 : value.fraction.val ≠ 0 := by
      intro f0; simp [e0, f0] at nonzero
    simp only [e0, ite_true, ite_eq_right f0]
    exact decimal _ _ f0
  · simp only [e0, ite_false]
    exact decimal _ _ (by omega)

private theorem shortestDigits_spec (value : Term.FiniteFloat) (nonzero : value.magnitude ≠ 0) :
    (shortestDigits value).1 ≠ 0 ∧
      (Term.FiniteFloat.ofScientific false (shortestDigits value).1 (shortestDigits value).2 =
          some { value with negative := false } ∨
        ((shortestDigits value).1 : Rat) * 10 ^ (shortestDigits value).2 = value.magnitude) := by
  unfold shortestDigits
  simp only
  cases found : (List.range' 1 17).findSome? (candidateDigits { value with negative := false }
      (decimalExponent value.magnitude)) with
  | some r =>
    obtain ⟨count, -, eq⟩ := List.exists_of_findSome?_eq_some found
    obtain ⟨d, s⟩ := r
    obtain ⟨nz, rounds⟩ := candidateDigits_spec eq
    exact ⟨nz, Or.inl rounds⟩
  | none =>
    obtain ⟨nz, exact⟩ := exactDigits_spec value nonzero
    exact ⟨nz, Or.inr exact⟩

/-- A float's text after its sign: a whole part, a point, a fraction, and an optional
exponent, denoting `value`. Only zero starts with the digit zero. -/
private def Parts (body : List UInt8) (value : Rat) : Prop :=
  ∃ whole fraction tail e, body = whole ++ 46 :: (fraction ++ tail) ∧
    whole ≠ [] ∧ (∀ b ∈ whole, isDigit b = true) ∧ (∀ r, whole = 48 :: r → r = []) ∧
    fraction ≠ [] ∧ (∀ b ∈ fraction, isDigit b = true) ∧
    ((tail = [] ∧ e = 0) ∨ ∃ k, tail = 101 :: intBytes k ∧ e = k) ∧
    (((whole ++ fraction).foldl digitStep 0 : Nat) : Rat) * 10 ^ (e - fraction.length) = value

private theorem decimalBytes_parts {d : Nat} (nonzero : d ≠ 0) :
    ∃ first rest, decimalBytes d = first :: rest ∧ first ≠ 48 ∧
      (∀ b ∈ decimalBytes d, isDigit b = true) ∧ (decimalBytes d).foldl digitStep 0 = d := by
  obtain ⟨first, rest, eq, low, -⟩ := decimalBytes_head d (by omega)
  refine ⟨first, rest, eq, ?_, decimalBytes_digits d, decimalBytes_value' d⟩
  intro h; subst h; simp at low

private theorem fixed_parts {d : Nat} (nonzero : d ≠ 0) (s : Int) :
    Parts (if ((decimalBytes d).length + s : Int) ≤ 0 then
        48 :: 46 :: (List.replicate ((decimalBytes d).length + s : Int).natAbs 48 ++ decimalBytes d)
      else if ((decimalBytes d).length + s : Int) < (decimalBytes d).length then
        (decimalBytes d).take ((decimalBytes d).length + s : Int).toNat ++
          46 :: (decimalBytes d).drop ((decimalBytes d).length + s : Int).toNat
      else decimalBytes d ++
        List.replicate (((decimalBytes d).length + s : Int).toNat - (decimalBytes d).length) 48 ++
          [46, 48])
      ((d : Rat) * 10 ^ s) := by
  obtain ⟨first, rest, text, first48, digits, value⟩ := decimalBytes_parts nonzero
  generalize decimalBytes d = t at text digits value
  subst text
  generalize hc : (first :: rest).length = count
  have count1 : 1 ≤ count := by rw [← hc]; simp
  split
  · rename_i nonpos
    refine ⟨[48], List.replicate ((count : Int) + s).natAbs 48 ++ first :: rest, [], 0,
      by simp, by simp, by simp [isDigit_48], fun r h => (List.cons.inj h).2.symm, by simp, ?_,
      Or.inl ⟨rfl, rfl⟩, ?_⟩
    · intro b mem
      simp only [List.mem_append] at mem
      rcases mem with m | m
      · exact isDigit_zeros _ b m
      · exact digits b m
    · have z : digitStep 0 48 = 0 := rfl
      rw [List.singleton_append, List.foldl_cons, z, foldl_digitStep, foldl_digitStep_append,
        foldl_digitStep_zeros, value, Nat.zero_mul, Nat.zero_add, Nat.zero_mul, Nat.zero_add]
      have : (0 : Int) - ((List.replicate ((count : Int) + s).natAbs (48 : UInt8) ++ first :: rest).length
          : Nat) = s := by simp [hc]; omega
      rw [this]
  · rename_i pos
    split
    · rename_i inside
      have p1 : 1 ≤ ((count : Int) + s).toNat := by omega
      refine ⟨(first :: rest).take ((count : Int) + s).toNat,
        (first :: rest).drop ((count : Int) + s).toNat, [], 0, by simp, ?_, ?_, ?_, ?_, ?_,
        Or.inl ⟨rfl, rfl⟩, ?_⟩
      · obtain ⟨k, hk⟩ : ∃ k, ((count : Int) + s).toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p1).symm⟩
        rw [hk]; simp
      · exact fun b m => digits b (List.mem_of_mem_take m)
      · obtain ⟨k, hk⟩ : ∃ k, ((count : Int) + s).toNat = k + 1 := ⟨_, (Nat.succ_pred_eq_of_pos p1).symm⟩
        rw [hk]; intro r h
        simp only [List.take_succ_cons, List.cons.injEq] at h
        exact absurd h.1 first48
      · intro h
        rw [List.drop_eq_nil_iff, hc] at h
        omega
      · exact fun b m => digits b (List.mem_of_mem_drop m)
      · rw [List.take_append_drop, value]
        have : (0 : Int) - ((first :: rest).drop ((count : Int) + s).toNat).length = s := by
          rw [List.length_drop, hc]; omega
        rw [this]
    · rename_i outside
      refine ⟨first :: rest ++ List.replicate (((count : Int) + s).toNat - count) 48, [48], [], 0,
        by simp, by simp, ?_, ?_, by simp, by simp [isDigit_48], Or.inl ⟨rfl, rfl⟩, ?_⟩
      · intro b mem
        simp only [List.mem_append] at mem
        rcases mem with m | m
        · exact digits b m
        · exact isDigit_zeros _ b m
      · intro r h
        simp only [List.cons_append, List.cons.injEq] at h
        exact absurd h.1 first48
      · rw [foldl_digitStep_append, foldl_digitStep_append, foldl_digitStep_zeros, value]
        have zero : [(48 : UInt8)].foldl digitStep 0 = 0 := rfl
        rw [zero]
        simp only [List.length_replicate, List.length_singleton, Nat.add_zero, Nat.pow_one]
        have := scale_ten d ((((count : Int) + s).toNat - count) + 1) s
        rw [show s - (((((count : Int) + s).toNat - count) + 1 : Nat) : Int) = 0 - ((1 : Nat) : Int)
          by omega, Nat.pow_succ, ← Nat.mul_assoc] at this
        exact this

private theorem scientific_parts {d : Nat} (nonzero : d ≠ 0) (s : Int) :
    Parts ((decimalBytes d).take 1 ++ 46 ::
        ((if ((decimalBytes d).drop 1).isEmpty then [48] else (decimalBytes d).drop 1) ++
          101 :: intBytes (((decimalBytes d).length + s : Int) - 1)))
      ((d : Rat) * 10 ^ s) := by
  obtain ⟨first, rest, text, first48, digits, value⟩ := decimalBytes_parts nonzero
  generalize decimalBytes d = t at text digits value
  subst text
  simp only [List.take_succ_cons, List.take_zero, List.drop_succ_cons, List.drop_zero]
  have leading : ∀ r, [first] = 48 :: r → r = [] := by
    intro r h; simp only [List.cons.injEq] at h; exact absurd h.1 first48
  have firstDigit : ∀ b ∈ [first], isDigit b = true := fun b m => digits b (by simp_all)
  cases rest with
  | nil =>
    refine ⟨[first], [48], _, _, rfl, by simp, firstDigit, leading, by simp, by simp [isDigit_48],
      Or.inr ⟨_, rfl, rfl⟩, ?_⟩
    rw [foldl_digitStep_append, show [first].foldl digitStep 0 = d from value]
    have zero : [(48 : UInt8)].foldl digitStep 0 = 0 := rfl
    rw [zero]
    have := scale_ten d 1 s
    simp only [List.length_singleton, Nat.pow_one, Nat.add_zero] at this ⊢
    have key : ∀ x : Int, x = s - ((1 : Nat) : Int) → ((d * 10 : Nat) : Rat) * 10 ^ x = d * 10 ^ s := by
      intro x hx; subst hx; exact this
    exact key _ (by omega)
  | cons r rs =>
    refine ⟨[first], r :: rs, 101 :: intBytes (((rs.length + 1 + 1 : Nat) : Int) + s - 1),
      ((rs.length + 1 + 1 : Nat) : Int) + s - 1, by simp, by simp, firstDigit, leading, by simp,
      fun b m => digits b (by simp_all), Or.inr ⟨_, rfl, rfl⟩, ?_⟩
    rw [List.singleton_append, value]
    rw [show ((rs.length + 1 + 1 : Nat) : Int) + s - 1 - ((r :: rs).length : Nat) = s by
      simp; omega]

private theorem parts_ite {c : Prop} [Decidable c] {a b : List UInt8} {value : Rat}
    (ha : Parts a value) (hb : Parts b value) : Parts (if c then a else b) value := by
  split <;> assumption

private theorem shortBytes_parts (value : Term.FiniteFloat) :
    ∃ body digits, shortBytes value = (if value.negative then [45] else []) ++ body ∧
      Parts body digits ∧ ∀ (m : Nat) (e : Int), (m : Rat) * 10 ^ e = digits →
        Term.FiniteFloat.ofScientific value.negative m e = some value := by
  by_cases zero : value.magnitude = 0
  · refine ⟨[48, 46, 48], 0, ?_, ⟨[48], [48], [], 0, rfl, by simp, by simp [isDigit_48],
      fun r h => (List.cons.inj h).2.symm, by simp, by simp [isDigit_48], Or.inl ⟨rfl, rfl⟩,
      by rw [show ([48] ++ [48] : List UInt8).foldl digitStep 0 = 0 from rfl]; simp⟩, ?_⟩
    · unfold shortBytes
      simp [zero]
    · intro m e h
      exact Term.FiniteFloat.ofScientific_magnitude value (by rw [h, zero])
  · obtain ⟨nonzero, rounds⟩ := shortestDigits_spec value zero
    generalize found : shortestDigits value = pair at nonzero rounds
    obtain ⟨d₀, s₀⟩ := pair
    simp only at nonzero rounds
    obtain ⟨stripped, strippedNonzero⟩ := stripZeros_value 20 d₀ s₀
    have strippedNonzero := strippedNonzero nonzero
    refine ⟨?body, ((stripZeros 20 d₀ s₀).1 : Rat) * 10 ^ (stripZeros 20 d₀ s₀).2, ?eq, ?parts,
      ?round⟩
    case eq =>
      unfold shortBytes
      rw [ite_eq_right (by simpa using zero), found]
    case parts =>
      exact parts_ite (fixed_parts strippedNonzero _) (scientific_parts strippedNonzero _)
    case round =>
      intro m e h
      have scaled : (m : Rat) * 10 ^ e = d₀ * 10 ^ s₀ := h.trans stripped
      rcases rounds with rounds | exact
      · have positive := (Term.FiniteFloat.ofScientific_congr scaled).trans rounds
        cases value with
        | mk negative exponent fraction =>
        cases negative
        · exact positive
        · exact Term.FiniteFloat.ofScientific_neg positive
      · exact Term.FiniteFloat.ofScientific_magnitude value (scaled.trans exact)

/-- `binary_to_float/1` reads back the text of `float_to_binary(Float, [short])`. -/
public theorem binary_to_float_float_to_binary (value : Term.FiniteFloat) :
    («float_to_binary/2» (.float value) (.cons (.atom "short") .nil) >>= «binary_to_float/1») =
      .ok (.float value) := by
  obtain ⟨body, digits, eq, ⟨whole, fraction, tail, e, parts, wne, wd, -, fne, fd, tl, scaled⟩,
    round⟩ := shortBytes_parts value
  have bytes : (ByteArray.mk (shortBytes value).toArray).toList = shortBytes value := by
    rw [toList_eq_data]
  simp only [«float_to_binary/2», Except.ok_bind, «binary_to_float/1»]
  rw [bytes, eq, parts, parseFloat_parts value.negative wne wd fne fd tl]
  simp only [round _ _ scaled]

private theorem isDigit_bounds {b : UInt8} (h : isDigit b = true) : 48 ≤ b.toNat ∧ b.toNat ≤ 57 := by
  simp only [isDigit, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨UInt8.le_iff_toNat_le.mp h.1, UInt8.le_iff_toNat_le.mp h.2⟩

/-- The text of `float_to_binary(Float, [short])`: an optional minus sign, decimal
digits that start with zero only for zero, a point, decimal digits, and an optional
exponent of `e`, an optional minus sign, and decimal digits. -/
public theorem float_to_binary_decimal (value : Term.FiniteFloat) :
    ∃ (sign whole fraction exponent : List UInt8),
      «float_to_binary/2» (.float value) (.cons (.atom "short") .nil) =
        .ok (.bitstring ⟨(sign ++ whole ++ 46 :: (fraction ++ exponent)).toArray⟩ 0
          (Term.Bitstring.valid_aligned _)) ∧
      (sign = [] ∨ sign = [45]) ∧ whole ≠ [] ∧ (∀ d ∈ whole, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (∀ rest, whole = 48 :: rest → rest = []) ∧ fraction ≠ [] ∧
      (∀ d ∈ fraction, 48 ≤ d.toNat ∧ d.toNat ≤ 57) ∧
      (exponent = [] ∨ ∃ esign digits, exponent = 101 :: (esign ++ digits) ∧
        (esign = [] ∨ esign = [45]) ∧ digits ≠ [] ∧ ∀ d ∈ digits, 48 ≤ d.toNat ∧ d.toNat ≤ 57) := by
  obtain ⟨body, -, eq, ⟨whole, fraction, tail, e, parts, wne, wd, leading, fne, fd, tl, -⟩, -⟩ :=
    shortBytes_parts value
  refine ⟨if value.negative then [45] else [], whole, fraction, tail, ?_, ?_, wne,
    fun d m => isDigit_bounds (wd d m), leading, fne, fun d m => isDigit_bounds (fd d m), ?_⟩
  · simp only [«float_to_binary/2», eq, parts, List.append_assoc]
  · split <;> simp
  · rcases tl with ⟨rfl, -⟩ | ⟨k, rfl, -⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨if k < 0 then [45] else [], decimalBytes k.natAbs, ?_, by split <;> simp,
        decimalBytes_ne_nil _, fun d m => isDigit_bounds (decimalBytes_digits _ d m)⟩
      unfold intBytes
      by_cases neg : k < 0
      · simp [neg]
      · simp only [neg, ite_false, List.nil_append]
        congr 2
        omega

public theorem iolist_to_binary_nil :
    «iolist_to_binary/1» .nil = .ok (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  simp [«iolist_to_binary/1», iodataBytes]

public theorem iolist_to_binary_binary (bytes : ByteArray) :
    «iolist_to_binary/1» (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) := by
  simp [«iolist_to_binary/1», iodataBytes]

/-- Nesting two valid iodata values preserves their concatenated byte sequence. -/
public theorem iolist_to_binary_join (left right : Term) (a b : ByteArray)
    (leftReturned : «iolist_to_binary/1» left = .ok (.bitstring a 0 (Term.Bitstring.valid_aligned a)))
    (rightReturned : «iolist_to_binary/1» right = .ok (.bitstring b 0 (Term.Bitstring.valid_aligned b))) :
    «iolist_to_binary/1» (.cons left right) =
      .ok (.bitstring (a ++ b) 0 (Term.Bitstring.valid_aligned _)) := by
  cases hl : iodataBytes left <;> simp [«iolist_to_binary/1», hl] at leftReturned
  cases hr : iodataBytes right <;> simp [«iolist_to_binary/1», hr] at rightReturned
  subst a b
  cases left <;> simp [iodataBytes] at hl <;>
    simp [«iolist_to_binary/1», iodataBytes, hl, hr]

/-- Adding a valid byte to an iolist prepends exactly that byte. -/
public theorem iolist_to_binary_byte_cons (byte : Int) (tail : Term) (bytes : ByteArray)
    (lower : 0 ≤ byte) (upper : byte ≤ 255)
    (returned : «iolist_to_binary/1» tail = .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))) :
    «iolist_to_binary/1» (.cons (.integer byte) tail) =
      .ok (.bitstring (ByteArray.mk #[UInt8.ofNat byte.toNat] ++ bytes) 0 (Term.Bitstring.valid_aligned _)) := by
  cases ht : iodataBytes tail <;> simp [«iolist_to_binary/1», ht] at returned
  subst bytes
  simp [«iolist_to_binary/1», iodataBytes, lower, upper, ht]

/-! ### `atom_to_list/1` properties -/

public theorem atom_to_list_atom (name : String) :
    «atom_to_list/1» (.atom name) =
      .ok (Term.list (name.toList.map fun char => .integer char.toNat)) := rfl

public theorem atom_to_list_badarg {term : Term} (notAtom : ∀ name, term ≠ .atom name) :
    «atom_to_list/1» term = .error (.error (.atom "badarg")) := by
  cases term <;> simp_all [«atom_to_list/1»]

public theorem atom_to_list_ok_iff (term result : Term) :
    «atom_to_list/1» term = .ok result ↔
      ∃ name, term = .atom name ∧
        result = Term.list (name.toList.map fun char => .integer char.toNat) := by
  cases term <;> simp [«atom_to_list/1», eq_comm]

public theorem atom_to_list_error_iff (term : Term) (exception : Exception) :
    «atom_to_list/1» term = .error exception ↔
      (∀ name, term ≠ .atom name) ∧ exception = .error (.atom "badarg") := by
  cases term <;> simp [«atom_to_list/1», eq_comm]

/-- Every element returned by `atom_to_list/1` is an integer Unicode scalar code point. -/
public theorem atom_to_list_codepoints (name : String) :
    ∃ codes : List Char,
      «atom_to_list/1» (.atom name) = .ok (Term.list (codes.map fun c => .integer c.toNat)) ∧
        ∀ c ∈ codes, 0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 0x10ffff ∧
          ((c.toNat : Int) < 0xd800 ∨ 0xdfff < (c.toNat : Int)) := by
  refine ⟨name.toList, rfl, fun c _ => ?_⟩
  have hv := c.valid
  simp only [Char.toNat]
  rcases hv with h | h <;> omega

private theorem charOfNat_toNat (b : UInt8) : (Char.ofNat b.toNat).toNat = b.toNat := by
  have hb : b.toNat < 256 := b.toNat_lt
  have hv : Nat.isValidChar b.toNat := Or.inl (by omega)
  simp only [Char.ofNat, hv, ↓reduceDIte, Char.ofNatAux, Char.toNat]
  rfl

/-- Converting a Latin-1 binary (of at most 255 bytes) to an atom and back to a list
recovers its byte values as integer code points. -/
public theorem atom_to_list_binary_to_atom_latin1 (bytes : List UInt8)
    (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0) (short : bytes.length ≤ 255) :
    («binary_to_atom/2» (.bitstring ⟨bytes.toArray⟩ 0 valid) (.atom "latin1") >>= «atom_to_list/1») =
      .ok (Term.list (bytes.map fun b => .integer b.toNat)) := by
  have size : ¬(ByteArray.mk bytes.toArray).size > 255 := by
    have : (ByteArray.mk bytes.toArray).size = bytes.length := by simp [ByteArray.size]
    omega
  simp only [«binary_to_atom/2», size, ↓reduceIte, Except.ok_bind, «atom_to_list/1»,
    toList_eq_data, String.toList_ofList, List.map_map]
  congr 2
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_def, charOfNat_toNat]

/-- Converting an ASCII UTF-8 binary (of at most 255 bytes) to an atom and back to a list
recovers its byte values as integer code points. -/
public theorem atom_to_list_binary_to_atom_ascii (bytes : List UInt8)
    (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0) (short : bytes.length ≤ 255)
    (ascii : ∀ b ∈ bytes, b < 0x80) :
    («binary_to_atom/1» (.bitstring ⟨bytes.toArray⟩ 0 valid) >>= «atom_to_list/1») =
      .ok (Term.list (bytes.map fun b => .integer b.toNat)) := by
  rw [binary_to_atom_ascii bytes valid short ascii]
  simp only [Except.ok_bind, «atom_to_list/1», String.toList_ofList, List.map_map]
  congr 2
  apply List.map_congr_left
  intro b _
  simp only [Function.comp_def, charOfNat_toNat]

/-- For Latin-1 atoms, `atom_to_binary/2` and `atom_to_list/1` agree elementwise on the
atom's code points. -/
public theorem atom_to_list_latin1_consistent (name : String)
    (latin1 : name.toList.all (·.toNat < 256) = true) :
    ∃ bytes : List UInt8,
      «atom_to_binary/2» (.atom name) (.atom "latin1") =
        .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) ∧
      «atom_to_list/1» (.atom name) = .ok (Term.list (bytes.map fun b => .integer b.toNat)) := by
  refine ⟨name.toList.map (UInt8.ofNat ·.toNat), ?_, ?_⟩
  · simp [«atom_to_binary/2», latin1]
  · simp only [«atom_to_list/1», List.map_map]
    congr 2
    apply List.map_congr_left
    intro c mc
    have hc : c.toNat < 256 := by
      have := List.all_eq_true.mp latin1 c mc
      simpa using this
    simp [Nat.mod_eq_of_lt hc]

private theorem ascii_toUTF8 (cs : List Char) (ascii : ∀ c ∈ cs, c.toNat < 128) :
    (String.ofList cs).toUTF8 = ⟨(cs.map (UInt8.ofNat ·.toNat)).toArray⟩ := by
  have enc : cs.utf8Encode = (cs.map (UInt8.ofNat ·.toNat)).toByteArray := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      have hc : c.toNat < 128 := ascii c (by simp)
      have hle : c.val.toNat ≤ 127 := by change c.val.toNat < 128 at hc; omega
      have hcEnc : String.utf8EncodeChar c = [UInt8.ofNat c.toNat] := by
        rw [String.utf8EncodeChar]
        simp only [hle, ↓reduceIte]
        rfl
      rw [List.utf8Encode_cons, List.utf8Encode_singleton, hcEnc, ih (fun x mx => ascii x (by simp [mx]))]
      change [UInt8.ofNat c.toNat].toByteArray ++ (cs.map (UInt8.ofNat ·.toNat)).toByteArray =
        ([UInt8.ofNat c.toNat] ++ cs.map (UInt8.ofNat ·.toNat)).toByteArray
      rw [List.toByteArray_append]
  apply bytes_of_toList
  rw [String.toUTF8_eq_toByteArray, String.toByteArray_ofList, enc,
    toList_eq_data, List.toList_data_toByteArray]

/-- Roundtrip for ASCII atoms of at most 255 characters through `atom_to_binary/1`,
`binary_to_atom/1`, and `atom_to_list/1`. -/
public theorem atom_to_list_ascii_roundtrip (name : String)
    (short : name.toList.length ≤ 255) (ascii : ∀ c ∈ name.toList, c.toNat < 128) :
    («atom_to_binary/1» (.atom name) >>= «binary_to_atom/1» >>= «atom_to_list/1») =
      «atom_to_list/1» (.atom name) := by
  have bytesEq : name.toUTF8 = ⟨(name.toList.map (UInt8.ofNat ·.toNat)).toArray⟩ := by
    have h := ascii_toUTF8 name.toList ascii
    rw [String.ofList_toList] at h
    exact h
  have valid : Term.Bitstring.Valid ⟨(name.toList.map (UInt8.ofNat ·.toNat)).toArray⟩ 0 :=
    Term.Bitstring.valid_aligned _
  have bShort : (name.toList.map (UInt8.ofNat ·.toNat)).length ≤ 255 := by simpa using short
  have bAscii : ∀ b ∈ name.toList.map (UInt8.ofNat ·.toNat), b < 0x80 := by
    intro b mb
    rw [List.mem_map] at mb
    obtain ⟨c, mc, rfl⟩ := mb
    have hc : c.toNat < 128 := ascii c mc
    apply UInt8.lt_iff_toNat_lt.mpr
    simpa [UInt8.toNat_ofNat, Nat.mod_eq_of_lt (by omega : c.toNat < 256)] using hc
  have binEq : «atom_to_binary/1» (.atom name) =
      .ok (.bitstring ⟨(name.toList.map (UInt8.ofNat ·.toNat)).toArray⟩ 0 valid) := by
    simp only [«atom_to_binary/1», «atom_to_binary/2», bytesEq]
  rw [binEq, Except.ok_bind, atom_to_list_binary_to_atom_ascii _ valid bShort bAscii]
  simp only [«atom_to_list/1», List.map_map]
  congr 2
  apply List.map_congr_left
  intro c mc
  have hc : c.toNat < 256 := by have := ascii c mc; omega
  simp [Nat.mod_eq_of_lt hc]

/-! ### `list_to_bitstring/1` properties -/

public theorem list_to_bitstring_nil :
    «list_to_bitstring/1» .nil = .ok (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) := by
  rfl

public theorem list_to_bitstring_not_list (term : Term)
    (notNil : term ≠ .nil) (notCons : ∀ head tail, term ≠ .cons head tail) :
    «list_to_bitstring/1» term = .error (.error (.atom "badarg")) := by
  cases term <;> simp_all [«list_to_bitstring/1»]

private theorem toBits_empty : Term.Bitstring.toBits ⟨#[]⟩ 0 = [] := by
  have hbs : Term.Bitstring.bitSize (⟨#[]⟩ : ByteArray) 0 = 0 := rfl
  simp only [Term.Bitstring.toBits, hbs, List.range_zero, List.map_nil]

private theorem bitstringListBits_of_ok (term : Term) (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last)
    (ok : «list_to_bitstring/1» term = .ok (.bitstring bytes last valid)) :
    bitstringListBits term = some (Term.Bitstring.toBits bytes last) := by
  cases term with
  | nil =>
    have hpack : Term.Bitstring.pack [] = ⟨#[]⟩ := by decide
    simp only [«list_to_bitstring/1», Term.Bitstring.ofBits, hpack,
      Except.ok.injEq, Term.bitstring.injEq] at ok
    rcases ok with ⟨rfl, hlast⟩
    have hlast0 : last = 0 := by simpa using hlast.symm
    subst hlast0
    rw [toBits_empty]
    rfl
  | cons head tail =>
    simp only [«list_to_bitstring/1»] at ok
    cases h : bitstringListBits (.cons head tail) with
    | none => simp [h] at ok
    | some bits =>
      simp only [h, Term.Bitstring.ofBits, Except.ok.injEq, Term.bitstring.injEq] at ok
      obtain ⟨rfl, hlast⟩ := ok
      have hlast' : ⟨bits.length % 8, Nat.mod_lt _ (by decide)⟩ = last := by
        simpa using hlast
      subst hlast'
      rw [Term.Bitstring.pack_toBits]
  | _ => simp [«list_to_bitstring/1»] at ok

public theorem list_to_bitstring_join (left right : Term) (a b : ByteArray) (ab bb : Fin 8)
    (va : Term.Bitstring.Valid a ab) (vb : Term.Bitstring.Valid b bb)
    (leftReturned : «list_to_bitstring/1» left = .ok (.bitstring a ab va))
    (rightReturned : «list_to_bitstring/1» right = .ok (.bitstring b bb vb)) :
    «list_to_bitstring/1» (.cons left right) =
      .ok (Term.Bitstring.ofBits (Term.Bitstring.toBits a ab ++ Term.Bitstring.toBits b bb)) := by
  have hl := bitstringListBits_of_ok left a ab va leftReturned
  have hr := bitstringListBits_of_ok right b bb vb rightReturned
  cases left with
  | nil =>
    have ha : Term.Bitstring.toBits a ab = [] := by
      simpa [bitstringListBits] using hl.symm
    rw [ha, List.nil_append, «list_to_bitstring/1», bitstringListBits]
    simp only [hr, Option.bind_some, Option.map_some, List.nil_append]
  | cons lh lt =>
    rw [«list_to_bitstring/1», bitstringListBits]
    simp only [hl, hr, Option.bind_some, Option.map_some]
  | _ => simp [«list_to_bitstring/1»] at leftReturned

public theorem list_to_bitstring_bitstring_pair (a b : ByteArray) (ab bb : Fin 8)
    (va : Term.Bitstring.Valid a ab) (vb : Term.Bitstring.Valid b bb) :
    «list_to_bitstring/1» (.cons (.bitstring a ab va) (.bitstring b bb vb)) =
      .ok (Term.Bitstring.ofBits (Term.Bitstring.toBits a ab ++ Term.Bitstring.toBits b bb)) := by
  rfl

public theorem list_to_bitstring_bitstring_cons (a : ByteArray) (ab : Fin 8)
    (va : Term.Bitstring.Valid a ab) (tail : Term) (b : ByteArray) (bb : Fin 8)
    (vb : Term.Bitstring.Valid b bb)
    (returned : «list_to_bitstring/1» tail = .ok (.bitstring b bb vb)) :
    «list_to_bitstring/1» (.cons (.bitstring a ab va) tail) =
      .ok (Term.Bitstring.ofBits (Term.Bitstring.toBits a ab ++ Term.Bitstring.toBits b bb)) := by
  have ht := bitstringListBits_of_ok tail b bb vb returned
  rw [«list_to_bitstring/1», bitstringListBits]
  simp only [ht, Option.bind_some, Option.map_some]

public theorem list_to_bitstring_cons_bitstring_tail (head : Term) (a b : ByteArray) (ab bb : Fin 8)
    (va : Term.Bitstring.Valid a ab) (vb : Term.Bitstring.Valid b bb)
    (headReturned : «list_to_bitstring/1» head = .ok (.bitstring a ab va)) :
    «list_to_bitstring/1» (.cons head (.bitstring b bb vb)) =
      .ok (Term.Bitstring.ofBits (Term.Bitstring.toBits a ab ++ Term.Bitstring.toBits b bb)) := by
  have hl := bitstringListBits_of_ok head a ab va headReturned
  cases head with
  | nil =>
    have ha : Term.Bitstring.toBits a ab = [] := by
      simpa [bitstringListBits] using hl.symm
    rw [ha, List.nil_append, «list_to_bitstring/1», bitstringListBits]
    simp only [bitstringListBits, Option.bind_some, Option.map_some, List.nil_append]
  | cons hh ht =>
    rw [«list_to_bitstring/1», bitstringListBits]
    simp only [hl, bitstringListBits, Option.bind_some, Option.map_some]
  | _ => simp [«list_to_bitstring/1»] at headReturned

public theorem list_to_bitstring_byte_cons (byte : Int) (tail : Term) (bytes : ByteArray)
    (last : Fin 8) (valid : Term.Bitstring.Valid bytes last)
    (lower : 0 ≤ byte) (upper : byte ≤ 255)
    (returned : «list_to_bitstring/1» tail = .ok (.bitstring bytes last valid)) :
    «list_to_bitstring/1» (.cons (.integer byte) tail) =
      .ok (Term.Bitstring.ofBits
        (Term.Bitstring.toBits ⟨#[UInt8.ofNat byte.toNat]⟩ 0 ++ Term.Bitstring.toBits bytes last)) := by
  have ht := bitstringListBits_of_ok tail bytes last valid returned
  rw [«list_to_bitstring/1», bitstringListBits]
  simp only [lower, upper, and_self, ↓reduceIte, ht, Option.bind_some, Option.map_some]

public theorem list_to_bitstring_byte_bitstring (byte : Int) (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) (lower : 0 ≤ byte) (upper : byte ≤ 255) :
    «list_to_bitstring/1» (.cons (.integer byte) (.bitstring bytes last valid)) =
      .ok (Term.Bitstring.ofBits
        (Term.Bitstring.toBits ⟨#[UInt8.ofNat byte.toNat]⟩ 0 ++ Term.Bitstring.toBits bytes last)) := by
  rw [«list_to_bitstring/1», bitstringListBits]
  simp only [lower, upper, and_self, ↓reduceIte, bitstringListBits, Option.bind_some, Option.map_some]

public theorem list_to_bitstring_invalid_byte (byte : Int) (tail : Term)
    (outOfRange : byte < 0 ∨ 255 < byte) :
    «list_to_bitstring/1» (.cons (.integer byte) tail) = .error (.error (.atom "badarg")) := by
  have h : ¬(0 ≤ byte ∧ byte ≤ 255) := by omega
  simp [«list_to_bitstring/1», bitstringListBits, h]

public theorem list_to_bitstring_invalid_tail (head tail : Term)
    (notNil : tail ≠ .nil)
    (notCons : ∀ h t, tail ≠ .cons h t)
    (notBitstring : ∀ bs last v, tail ≠ .bitstring bs last v) :
    «list_to_bitstring/1» (.cons head tail) = .error (.error (.atom "badarg")) := by
  have ht : bitstringListBits tail = none := by
    cases tail with
    | nil => exact absurd rfl notNil
    | cons h t => exact absurd rfl (notCons h t)
    | bitstring bs last v => exact absurd rfl (notBitstring bs last v)
    | _ => rfl
  cases head <;> simp [«list_to_bitstring/1», bitstringListBits, ht]

public theorem list_to_bitstring_invalid_head (head tail : Term)
    (notInt : ∀ n, head ≠ .integer n)
    (notNil : head ≠ .nil)
    (notCons : ∀ h t, head ≠ .cons h t)
    (notBitstring : ∀ bs last v, head ≠ .bitstring bs last v) :
    «list_to_bitstring/1» (.cons head tail) = .error (.error (.atom "badarg")) := by
  cases head with
  | integer n => exact absurd rfl (notInt n)
  | nil => exact absurd rfl notNil
  | cons h t => exact absurd rfl (notCons h t)
  | bitstring bs last v => exact absurd rfl (notBitstring bs last v)
  | _ => simp [«list_to_bitstring/1», bitstringListBits]

private theorem bitSize_aligned (bs : ByteArray) : Term.Bitstring.bitSize bs 0 = bs.size * 8 := by
  simp only [Term.Bitstring.bitSize]
  split
  · rename_i h; simp [h]
  · simp

private theorem toBits_append_aligned (a b : ByteArray) :
    Term.Bitstring.toBits (a ++ b) 0 = Term.Bitstring.toBits a 0 ++ Term.Bitstring.toBits b 0 := by
  apply List.ext_getElem
  · rw [List.length_append, Term.Bitstring.toBits_length_aligned,
      Term.Bitstring.toBits_length_aligned, Term.Bitstring.toBits_length_aligned,
      ByteArray.size_append, Nat.add_mul]
  · intro i hi₁ hi₂
    have hi : i < (a ++ b).size * 8 := by
      simpa only [Term.Bitstring.toBits_length_aligned] using hi₁
    simp only [Term.Bitstring.toBits, bitSize_aligned] at hi₁ hi₂ ⊢
    by_cases hlt : i < a.size * 8
    · rw [List.getElem_append_left (by simp only [List.length_map, List.length_range]; exact hlt)]
      simp only [List.getElem_map, List.getElem_range]
      have hidx : i / 8 < a.size := by omega
      have hidxAB : i / 8 < (a ++ b).size := by rw [ByteArray.size_append]; omega
      rw [getElem!_pos (a ++ b) _ hidxAB, getElem!_pos a _ hidx]
      simp only [ByteArray.getElem_eq_getElem_data, ByteArray.data_append,
        Array.getElem_append_left (show i / 8 < a.data.size from hidx)]
    · have hge : a.size * 8 ≤ i := by omega
      rw [List.getElem_append_right (by simp only [List.length_map, List.length_range]; exact hge)]
      simp only [List.getElem_map, List.getElem_range, List.length_map, List.length_range]
      have hidxB : (i - a.size * 8) / 8 < b.size := by rw [ByteArray.size_append] at hi; omega
      have hidxAB : i / 8 < (a ++ b).size := by rw [ByteArray.size_append] at hi ⊢; omega
      have hdiv : i / 8 = a.size + (i - a.size * 8) / 8 := by omega
      have hmod : i % 8 = (i - a.size * 8) % 8 := by omega
      rw [getElem!_pos (a ++ b) _ hidxAB, getElem!_pos b _ hidxB]
      simp only [ByteArray.getElem_eq_getElem_data, hdiv, hmod, ByteArray.data_append,
        Array.getElem_append_right (show a.data.size ≤ a.size + (i - a.size * 8) / 8 from
          Nat.le_add_right _ _)]
      simp only [show a.size + (i - a.size * 8) / 8 - a.data.size = (i - a.size * 8) / 8 from
        Nat.add_sub_cancel_left _ _]

private theorem bitstringListBits_of_iodataBytes (input : Term) (bytes : ByteArray)
    (ok : iodataBytes input = some bytes) :
    bitstringListBits input = some (Term.Bitstring.toBits bytes 0) := by
  induction input generalizing bytes with
  | nil =>
    simp only [iodataBytes, Option.some.injEq] at ok
    subst bytes
    rw [bitstringListBits, toBits_empty]
  | bitstring bs last valid =>
    simp only [iodataBytes] at ok
    by_cases aligned : last = 0
    · subst aligned
      simp only [↓reduceIte, Option.some.injEq] at ok
      subst ok
      rfl
    · simp [aligned] at ok
  | cons head tail ihHead ihTail =>
    simp only [iodataBytes] at ok
    cases htail : iodataBytes tail with
    | none =>
      cases head <;> simp [htail] at ok
      try (split at ok <;> simp at ok)
    | some rest =>
      have ihT := ihTail rest htail
      cases head with
      | integer byte =>
        simp only [htail] at ok
        split at ok
        · rename_i range
          simp only [Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ok
          subst ok
          rw [bitstringListBits]
          simp only [range, and_self, ↓reduceIte, ihT, Option.bind_some, Option.map_some,
            toBits_append_aligned]
        · simp at ok
      | nil =>
        simp only [htail, iodataBytes, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ok
        subst ok
        have hemp : (⟨#[]⟩ : ByteArray) ++ rest = rest := by
          apply ByteArray.ext
          simp [ByteArray.data_append]
        rw [bitstringListBits]
        simp only [ihT, Option.bind_some, Option.map_some, List.nil_append, hemp]
      | bitstring bs last v =>
        simp only [htail, iodataBytes] at ok
        by_cases aligned : last = 0
        · subst aligned
          simp only [↓reduceIte, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ok
          subst ok
          rw [bitstringListBits]
          simp only [ihT, Option.bind_some, Option.map_some, toBits_append_aligned]
        · simp [aligned] at ok
      | cons h t =>
        simp only [htail] at ok
        cases hhead : iodataBytes (.cons h t) with
        | none => simp [hhead] at ok
        | some first =>
          simp only [hhead, Bind.bind, Option.bind, Pure.pure, Option.some.injEq] at ok
          subst ok
          have ihH := ihHead first hhead
          rw [bitstringListBits]
          simp only [ihH, ihT, Option.bind_some, Option.map_some, toBits_append_aligned]
      | _ => simp [htail, iodataBytes] at ok
  | _ => simp [iodataBytes] at ok

/-- On any list (`[]` or `[_ | _]`), `list_to_bitstring/1` agrees with `iolist_to_binary/1`
whenever `iolist_to_binary/1` succeeds. -/
public theorem list_to_bitstring_of_iolist_to_binary (input result : Term)
    (isList : input = .nil ∨ ∃ head tail, input = .cons head tail)
    (ok : «iolist_to_binary/1» input = .ok result) :
    «list_to_bitstring/1» input = .ok result := by
  cases hio : iodataBytes input with
  | none => simp [«iolist_to_binary/1», hio] at ok
  | some bytes =>
    simp only [«iolist_to_binary/1», hio, Except.ok.injEq] at ok
    subst result
    have hbits := bitstringListBits_of_iodataBytes input bytes hio
    rcases isList with rfl | ⟨head, tail, rfl⟩
    · simp [iodataBytes] at hio
      subst bytes
      rfl
    · simp [«list_to_bitstring/1», hbits, Term.Bitstring.ofBits_toBits_aligned]

/-! ### `list_to_tuple/1` properties -/

private theorem list_of_properList? {t : Term} {xs : List Term}
    (h : Term.properList? t = some xs) : t = Term.list xs := by
  induction t generalizing xs with
  | nil =>
    simp [Term.properList?] at h
    subst h
    rfl
  | cons head tail _ ihTail =>
    simp only [Term.properList?, Option.map_eq_some_iff] at h
    rcases h with ⟨ys, hys, rfl⟩
    rw [ihTail hys]
  | _ => simp [Term.properList?] at h

public theorem list_to_tuple_tuple_to_list (elements : Array Term) :
    («tuple_to_list/1» (.tuple elements) >>= «list_to_tuple/1») = .ok (.tuple elements) := by
  simp [«tuple_to_list/1», «list_to_tuple/1»]

public theorem tuple_to_list_list_to_tuple (elements : List Term) :
    («list_to_tuple/1» (Term.list elements) >>= «tuple_to_list/1») = .ok (Term.list elements) := by
  simp [«list_to_tuple/1», «tuple_to_list/1»]

public theorem list_to_tuple_badarg {value : Term} (improper : Term.properList? value = none) :
    «list_to_tuple/1» value = .error (.error (.atom "badarg")) := by
  simp [«list_to_tuple/1», improper]

public theorem list_to_tuple_ok_iff (value result : Term) :
    «list_to_tuple/1» value = .ok result ↔
      ∃ elements, value = Term.list elements ∧ result = .tuple elements.toArray := by
  constructor
  · intro h
    cases hp : Term.properList? value with
    | none => simp [«list_to_tuple/1», hp] at h
    | some elems =>
      simp [«list_to_tuple/1», hp] at h
      exact ⟨elems, list_of_properList? hp, h.symm⟩
  · rintro ⟨elems, rfl, rfl⟩
    simp [«list_to_tuple/1»]

public theorem list_to_tuple_error_iff (value : Term) (exception : Exception) :
    «list_to_tuple/1» value = .error exception ↔
      Term.properList? value = none ∧ exception = .error (.atom "badarg") := by
  cases hp : Term.properList? value <;> simp [«list_to_tuple/1», hp, eq_comm]

/-! ### `iolist_size/1` properties -/

private theorem iodataSize_eq_iodataBytes_size (value : Term) :
    iodataSize value = (iodataBytes value).map ByteArray.size := by
  induction value with
  | nil => rfl
  | bitstring bs last valid =>
    by_cases aligned : last = 0 <;> simp [iodataSize, iodataBytes, aligned]
  | cons head tail ihHead ihTail =>
    cases head with
    | integer byte =>
      by_cases range : 0 ≤ byte ∧ byte ≤ 255
      · simp only [iodataSize, iodataBytes, range, and_self, ↓reduceIte,
          Bind.bind, Option.bind, Pure.pure, ihTail]
        cases iodataBytes tail with
        | none => rfl
        | some rest =>
          have h1 : (⟨#[UInt8.ofNat byte.toNat]⟩ : ByteArray).size = 1 := rfl
          simp [ByteArray.size_append, h1]
      · simp [iodataSize, iodataBytes, range]
    | nil =>
      simp only [iodataSize, iodataBytes, Bind.bind, Option.bind, Pure.pure, ihTail]
      cases iodataBytes tail with
      | none => rfl
      | some rest =>
        have h0 : (⟨#[]⟩ : ByteArray).size = 0 := rfl
        simp [ByteArray.size_append, h0]
    | bitstring bs last valid =>
      simp only [iodataSize, iodataBytes, Bind.bind, Option.bind, Pure.pure, ihTail]
      by_cases aligned : last = 0 <;> cases iodataBytes tail <;> simp [aligned, ByteArray.size_append]
    | cons h t =>
      change (do let first ← iodataSize (.cons h t); let rest ← iodataSize tail; pure (first + rest)) =
        Option.map ByteArray.size
          (do let first ← iodataBytes (.cons h t); let rest ← iodataBytes tail; pure (first ++ rest))
      simp only [Bind.bind, Option.bind, Pure.pure]
      rw [ihHead, ihTail]
      cases iodataBytes (.cons h t) <;> cases iodataBytes tail <;> simp [ByteArray.size_append]
    | _ => simp [iodataSize, iodataBytes]
  | _ => simp [iodataSize, iodataBytes]

/-- `iolist_size/1` agrees with `iolist_to_binary/1` followed by `byte_size/1` on every
term, both returning the same byte count on valid iodata and raising `badarg` otherwise. -/
public theorem iolist_size_eq_byte_size_iolist_to_binary (value : Term) :
    «iolist_size/1» value = («iolist_to_binary/1» value >>= «byte_size/1») := by
  simp only [«iolist_size/1», «iolist_to_binary/1», iodataSize_eq_iodataBytes_size]
  cases iodataBytes value with
  | none => rfl
  | some bytes => simp [«byte_size/1»]

public theorem iolist_size_nil :
    «iolist_size/1» .nil = .ok (.integer 0) := by
  simp [«iolist_size/1», iodataSize]

public theorem iolist_size_binary (bytes : ByteArray) :
    «iolist_size/1» (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) =
      .ok (.integer bytes.size) := by
  simp [«iolist_size/1», iodataSize]

public theorem iolist_size_unaligned (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) (unaligned : last ≠ 0) :
    «iolist_size/1» (.bitstring bytes last valid) = .error (.error (.atom "badarg")) := by
  simp [«iolist_size/1», iodataSize, unaligned]

public theorem iolist_size_invalid_byte (byte : Int) (tail : Term)
    (outOfRange : byte < 0 ∨ 255 < byte) :
    «iolist_size/1» (.cons (.integer byte) tail) = .error (.error (.atom "badarg")) := by
  have h : ¬(0 ≤ byte ∧ byte ≤ 255) := by omega
  simp [«iolist_size/1», iodataSize, h]

public theorem iolist_size_join (left right : Term) (a b : Nat)
    (leftReturned : «iolist_size/1» left = .ok (.integer a))
    (rightReturned : «iolist_size/1» right = .ok (.integer b)) :
    «iolist_size/1» (.cons left right) = .ok (.integer (a + b)) := by
  cases hl : iodataSize left <;> simp [«iolist_size/1», hl] at leftReturned
  cases hr : iodataSize right <;> simp [«iolist_size/1», hr] at rightReturned
  obtain ⟨rfl⟩ := by simpa using leftReturned
  obtain ⟨rfl⟩ := by simpa using rightReturned
  cases left <;> simp [iodataSize] at hl <;> simp [«iolist_size/1», iodataSize, hl, hr]

public theorem iolist_size_byte_cons (byte : Int) (tail : Term) (rest : Nat)
    (lower : 0 ≤ byte) (upper : byte ≤ 255)
    (returned : «iolist_size/1» tail = .ok (.integer rest)) :
    «iolist_size/1» (.cons (.integer byte) tail) = .ok (.integer (1 + rest)) := by
  cases ht : iodataSize tail <;> simp [«iolist_size/1», ht] at returned
  obtain ⟨rfl⟩ := by simpa using returned
  simp [«iolist_size/1», iodataSize, lower, upper, ht]

/-! ### `list_to_integer/1` properties -/

private theorem byteList?_of_bytes (bytes : List UInt8) :
    byteList? (Term.list (bytes.map fun b => .integer b.toNat)) = some bytes := by
  induction bytes with
  | nil => rfl
  | cons b bs ih =>
    have h0 : (0 : Int) ≤ b.toNat := Int.natCast_nonneg _
    have h255 : (b.toNat : Int) ≤ 255 := by have := b.toNat_lt; omega
    simp only [List.map_cons, byteList?, h0, h255, and_self, ↓reduceIte, ih]
    simp [UInt8.ofNat_toNat]

/-- On proper lists of byte values `0..255`, `list_to_integer/1` agrees with
`binary_to_integer/1` on the corresponding byte-aligned binary. -/
public theorem list_to_integer_eq_binary_to_integer (bytes : List UInt8)
    (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0) :
    «list_to_integer/1» (Term.list (bytes.map fun b => .integer b.toNat)) =
      «binary_to_integer/1» (.bitstring ⟨bytes.toArray⟩ 0 valid) := by
  simp only [«list_to_integer/1», byteList?_of_bytes, «binary_to_integer/1», toList_eq_data]

/-- `list_to_integer/1` reads back the decimal text produced by `integer_to_binary/1`. -/
public theorem list_to_integer_integer_to_binary (n : Int) :
    («integer_to_binary/1» (.integer n) >>= fun
      | .bitstring bytes 0 _ =>
        «list_to_integer/1» (Term.list (bytes.toList.map fun b => .integer b.toNat))
      | _ => .error (.error (.atom "badarg"))) = .ok (.integer n) := by
  obtain ⟨first, rest, eq, _, _⟩ := integer_to_binary_decimal n
  have roundtrip := binary_to_integer_integer_to_binary n
  rw [eq, Except.ok_bind] at roundtrip ⊢
  rw [← roundtrip]
  have hlist := list_to_integer_eq_binary_to_integer ((if n < 0 then [45] else []) ++ first :: rest)
    (Term.Bitstring.valid_aligned _)
  simp only [List.map_append, List.map_cons] at hlist
  simpa [toList_eq_data] using hlist

public theorem list_to_integer_nil :
    «list_to_integer/1» .nil = .error (.error (.atom "badarg")) := by
  simp [«list_to_integer/1», byteList?, splitSign, digitsValue]

public theorem list_to_integer_badarg_non_list {value : Term}
    (notNil : value ≠ .nil) (notCons : ∀ head tail, value ≠ .cons head tail) :
    «list_to_integer/1» value = .error (.error (.atom "badarg")) := by
  cases value <;> simp_all [«list_to_integer/1», byteList?]

public theorem list_to_integer_decimal (digits : List UInt8) (neg : Bool)
    (nonempty : digits ≠ []) (allDigits : ∀ b ∈ digits, 48 ≤ b ∧ b ≤ 57) :
    «list_to_integer/1»
        (Term.list (((if neg then ([45] : List UInt8) else []) ++ digits).map
          fun (b : UInt8) => .integer b.toNat)) =
      .ok (.integer (let n : Nat := digits.foldl (fun (acc : Nat) (b : UInt8) => acc * 10 + (b.toNat - 48)) 0
        if neg then -(n : Int) else n)) := by
  have hdigits : ∀ b ∈ digits, isDigit b = true := by
    intro b hb
    obtain ⟨h1, h2⟩ := allDigits b hb
    simp [isDigit, h1, h2]
  have hdv : digitsValue digits =
      some (digits.foldl (fun (acc : Nat) (b : UInt8) => acc * 10 + (b.toNat - 48)) 0) :=
    digitsValue_eq nonempty hdigits
  have hsplit : splitSign ((if neg then ([45] : List UInt8) else []) ++ digits) = (neg, digits) := by
    cases neg
    · obtain ⟨b, rest, rfl⟩ := List.exists_cons_of_ne_nil nonempty
      have hb := hdigits b (by simp)
      simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]
      unfold splitSign
      split
      · rename_i eq; cases eq; simp [isDigit] at hb
      · rename_i eq; cases eq; simp [isDigit] at hb
      · rfl
    · rfl
  simp only [«list_to_integer/1», byteList?_of_bytes, hsplit, hdv]

/-! ### `integer_to_binary/2` properties -/

private theorem baseBytes_ten (hb : 2 ≤ 10) (m : Nat) : baseBytes 10 hb m = decimalBytes m := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [baseBytes, decimalBytes]
    split
    · rename_i hlt
      simp [baseDigit, hlt]
    · rename_i hge
      have hm : m % 10 < 10 := Nat.mod_lt _ (by decide)
      rw [ih (m / 10) (by omega)]
      simp [baseDigit, hm]

/-- Base-10 `integer_to_binary/2` agrees with `integer_to_binary/1` for every integer. -/
public theorem integer_to_binary_2_base10 (n : Int) :
    «integer_to_binary/2» (.integer n) (.integer 10) = «integer_to_binary/1» (.integer n) := by
  have hrange : (2 : Int) ≤ 10 ∧ (10 : Int) ≤ 36 := by omega
  have h10 : (10 : Int).toNat = 10 := rfl
  have h2 : (2 : Nat) ≤ (10 : Int).toNat := by omega
  have repr (m : Nat) : m.repr.toByteArray = (decimalBytes m).toByteArray := repr_bytes m
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, «integer_to_binary/1»,
    String.toUTF8_eq_toByteArray, Int.toString_eq_repr, Int.repr_eq_ite]
  have hb : ∀ m, baseBytes (10 : Int).toNat h2 m = decimalBytes m := by
    intro m
    have := baseBytes_ten (by decide) m
    simpa [h10] using this
  by_cases nonneg : 0 ≤ n
  · have hn : ¬n < 0 := by omega
    have hnat : n.natAbs = n.toNat := by omega
    have hbytes : n.toNat.repr.toByteArray = ⟨(decimalBytes n.toNat).toArray⟩ := by
      apply bytes_of_toList
      rw [repr, toList_eq_data, List.toList_data_toByteArray]
    simp only [nonneg, hn, ↓reduceIte, hb, hnat, hbytes]
  · have hn : n < 0 := by omega
    have hnat : n.natAbs = (-n).toNat := by omega
    have hbytes : ("-" ++ (-n).toNat.repr).toByteArray =
        ⟨(45 :: decimalBytes (-n).toNat).toArray⟩ := by
      apply bytes_of_toList
      have sign : ("-" : String).toByteArray.data.toList = [45] := by decide
      rw [String.toByteArray_append, toList_eq_data, ByteArray.data_append,
        Array.toList_append, sign, ← toList_eq_data, repr, toList_eq_data,
        List.toList_data_toByteArray]
      rfl
    simp only [nonneg, hn, ↓reduceIte, hb, hnat, hbytes]

public theorem integer_to_binary_2_bad_base (value : Term) {base : Int}
    (outOfRange : base < 2 ∨ 36 < base) :
    «integer_to_binary/2» value (.integer base) = .error (.error (.atom "badarg")) := by
  have h : ¬(2 ≤ base ∧ base ≤ 36) := by omega
  cases value <;> simp [«integer_to_binary/2», h]

public theorem integer_to_binary_2_badarg (value base : Term)
    (invalid : (∀ n, value ≠ .integer n) ∨ (∀ b, base ≠ .integer b)) :
    «integer_to_binary/2» value base = .error (.error (.atom "badarg")) := by
  cases value <;> cases base <;> simp_all [«integer_to_binary/2»]

private theorem baseBytes_ne_nil (base : Nat) (hb : 2 ≤ base) (m : Nat) :
    baseBytes base hb m ≠ [] := by
  rw [baseBytes]; split <;> simp

private theorem baseDigit_valid {d base : Nat} (hb : base ≤ 36) (hd : d < base) :
    (48 ≤ (baseDigit d).toNat ∧ (baseDigit d).toNat ≤ 57) ∨
      (65 ≤ (baseDigit d).toNat ∧ (baseDigit d).toNat ≤ 90) := by
  simp only [baseDigit]
  split
  · left; simp [UInt8.toNat_ofNat]; omega
  · right; simp [UInt8.toNat_ofNat]; omega

private theorem baseBytes_valid (base : Nat) (hb2 : 2 ≤ base) (hb36 : base ≤ 36) (m : Nat) :
    ∀ b ∈ baseBytes base hb2 m,
      (48 ≤ b.toNat ∧ b.toNat ≤ 57) ∨ (65 ≤ b.toNat ∧ b.toNat ≤ 90) := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    rw [baseBytes]
    split
    · rename_i hlt
      intro b mem
      rw [List.mem_singleton] at mem
      subst mem
      exact baseDigit_valid hb36 hlt
    · intro b mem
      simp only [List.mem_append, List.mem_singleton] at mem
      rcases mem with mem | rfl
      · exact ih (m / base) (Nat.div_lt_self (by omega) hb2) b mem
      · exact baseDigit_valid hb36 (Nat.mod_lt m (by omega))

public theorem integer_to_binary_2_digits (n : Int) {base : Int}
    (lower : 2 ≤ base) (upper : base ≤ 36) :
    ∃ digits : List UInt8,
      «integer_to_binary/2» (.integer n) (.integer base) =
        .ok (.bitstring ⟨((if n < 0 then [45] else []) ++ digits).toArray⟩ 0
          (Term.Bitstring.valid_aligned _)) ∧
      digits ≠ [] ∧
      ∀ d ∈ digits, (48 ≤ d.toNat ∧ d.toNat ≤ 57) ∨ (65 ≤ d.toNat ∧ d.toNat ≤ 90) := by
  have hrange : 2 ≤ base ∧ base ≤ 36 := ⟨lower, upper⟩
  refine ⟨baseBytes base.toNat (by omega) n.natAbs, ?_, baseBytes_ne_nil _ _ _,
    baseBytes_valid _ (by omega) (by omega) _⟩
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte]
  split <;> rfl

public theorem integer_to_binary_2_small (n : Nat) {base : Int}
    (lower : 2 ≤ base) (upper : base ≤ 36) (lt : n < base.toNat) :
    «integer_to_binary/2» (.integer n) (.integer base) =
      .ok (.bitstring ⟨#[UInt8.ofNat (if n < 10 then 48 + n else 55 + n)]⟩ 0
        (Term.Bitstring.valid_aligned _)) := by
  have hrange : 2 ≤ base ∧ base ≤ 36 := ⟨lower, upper⟩
  have hn : ¬(n : Int) < 0 := by omega
  have hnat : (n : Int).natAbs = n := Int.natAbs_natCast n
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, hn, ↓reduceIte, hnat]
  unfold baseBytes
  simp [lt, baseDigit]

private theorem baseBytes_step (base : Nat) (hb : 2 ≤ base) (n : Nat) (h : ¬n < base) :
    baseBytes base hb n = baseBytes base hb (n / base) ++ [baseDigit (n % base)] := by
  rw [baseBytes]
  simp [h]

public theorem integer_to_binary_2_step (n : Nat) {base : Int}
    (lower : 2 ≤ base) (upper : base ≤ 36) (ge : base.toNat ≤ n) (bytes : ByteArray)
    (quot : «integer_to_binary/2» (.integer ((n / base.toNat : Nat) : Int)) (.integer base) =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))) :
    «integer_to_binary/2» (.integer n) (.integer base) =
      .ok (.bitstring
        (bytes ++ ⟨#[UInt8.ofNat (let d := n % base.toNat; if d < 10 then 48 + d else 55 + d)]⟩)
        0 (Term.Bitstring.valid_aligned _)) := by
  have hrange : 2 ≤ base ∧ base ≤ 36 := ⟨lower, upper⟩
  have hq : ¬((n / base.toNat : Nat) : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
  have hqnat : ((n / base.toNat : Nat) : Int).natAbs = n / base.toNat := Int.natAbs_natCast _
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, hq, ↓reduceIte, hqnat,
    Except.ok.injEq, Term.bitstring.injEq] at quot
  obtain ⟨hqbytes, -⟩ := quot
  have hn : ¬(n : Int) < 0 := Int.not_lt.mpr (Int.natCast_nonneg _)
  have hnat : (n : Int).natAbs = n := Int.natAbs_natCast n
  have hnotlt : ¬n < base.toNat := by omega
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, hn, ↓reduceIte, hnat,
    baseBytes_step _ _ n hnotlt]
  congr 2
  apply ByteArray.ext
  rw [← hqbytes]
  simp [ByteArray.data_append, baseDigit]

public theorem integer_to_binary_2_neg (n : Int) {base : Int} (neg : n < 0)
    (lower : 2 ≤ base) (upper : base ≤ 36) (bytes : ByteArray)
    (pos : «integer_to_binary/2» (.integer (-n)) (.integer base) =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes))) :
    «integer_to_binary/2» (.integer n) (.integer base) =
      .ok (.bitstring (⟨#[45]⟩ ++ bytes) 0 (Term.Bitstring.valid_aligned _)) := by
  have hrange : 2 ≤ base ∧ base ≤ 36 := ⟨lower, upper⟩
  have hpos : ¬(-n) < 0 := by omega
  have hnat : (-n).natAbs = n.natAbs := Int.natAbs_neg n
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, hpos, ↓reduceIte, hnat,
    Except.ok.injEq, Term.bitstring.injEq] at pos
  obtain ⟨hpbytes, -⟩ := pos
  simp only [«integer_to_binary/2», hrange, and_self, ↓reduceDIte, neg, ↓reduceIte]
  congr 2
  apply ByteArray.ext
  rw [← hpbytes]
  simp [ByteArray.data_append]

end Erlang.erlang
