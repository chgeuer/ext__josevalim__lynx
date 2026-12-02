module

import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.erlang
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Conversions
open Lynx

-- The iodata grammar permits arbitrarily nested lists, binary tails, and byte
-- elements. Integer tails and partial bytes are outside that grammar.
inductive Flattens : Term → ByteArray → Prop
  | binary (bytes : ByteArray) : Flattens (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) bytes
  | nil : Flattens .nil ⟨#[]⟩
  | byte (value : Int) (tail : Term) (bytes : ByteArray)
      (lower : 0 ≤ value) (upper : value ≤ 255) (rest : Flattens tail bytes) :
      Flattens (.cons (.integer value) tail) (ByteArray.mk #[UInt8.ofNat value.toNat] ++ bytes)
  | nested (head tail : Term) (a b : ByteArray) (first : Flattens head a) (rest : Flattens tail b) :
      Flattens (.cons head tail) (a ++ b)

theorem iodata_total_and_exact (input : Term) (bytes : ByteArray) (valid : Flattens input bytes) :
    Erlang.erlang.«iolist_to_binary/1» input =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) := by
  induction valid with
  | binary bytes => exact Erlang.erlang.iolist_to_binary_binary bytes
  | nil => exact Erlang.erlang.iolist_to_binary_nil
  | byte value tail bytes lower upper _ ih =>
    exact Erlang.erlang.iolist_to_binary_byte_cons value tail bytes lower upper ih
  | nested head tail a b _ _ first rest =>
    exact Erlang.erlang.iolist_to_binary_join head tail a b first rest

/-! Number conversions, checked against Erlang/OTP 29.1.2. -/

private meta def binary (text : String) : Term := .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

private meta def rendered : Except Exception Term → String
  | .ok (.integer value) => toString value
  | .ok (.float value) =>
    match Erlang.erlang.«float_to_binary/2» (.float value) (.cons (.atom "short") .nil) with
    | .ok (.bitstring bytes 0 _) => String.fromUTF8! bytes
    | _ => "invalid"
  | .ok (.bitstring bytes 0 _) =>
    match String.fromUTF8? bytes with
    | some text => text
    | none => String.ofList (bytes.toList.map fun byte => Char.ofNat byte.toNat)
  | .error (.error (.atom "badarg")) => "badarg"
  | _ => "invalid"

private meta def integerCases : List (String × String) := [  ("+12", "12"),
  ("-0", "0"),
  ("007", "7"),
  ("", "badarg"),
  ("-", "badarg"),
  ("1_000", "badarg"),
  (" 1", "badarg"),
  ("1 ", "badarg"),
  ("1.0", "badarg"),
  ("123456789012345678901234567890", "123456789012345678901234567890"),
  ("--1", "badarg"),
  ("+-1", "badarg"),
  ("0x10", "badarg")]
#guard integerCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_integer/1» (binary input)) == expected

-- Float syntax, overflow to `badarg`, underflow, and rounding at the subnormal midpoint.
private meta def floatCases : List (String × String) := [
  ("1.0", "1.0"),
  ("1e5", "badarg"),
  ("1.e5", "badarg"),
  (".5", "badarg"),
  ("1.0E+5", "1.0e5"),
  ("1.0e400", "badarg"),
  ("-0.0", "-0.0"),
  ("+1.5", "1.5"),
  ("1.0e-400", "0.0"),
  ("1.5e", "badarg"),
  ("1.5e+", "badarg"),
  ("1", "badarg"),
  ("0.1e1_0", "badarg"),
  ("1.7976931348623157e308", "1.7976931348623157e308"),
  ("1.7976931348623159e308", "badarg"),
  ("2.4703282292062327e-324", "0.0"),
  ("2.4703282292062328e-324", "5.0e-324"),
  ("00.10", "0.1")]
#guard floatCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_float/1» (binary input)) == expected

-- Shortest digits, notation choice and its tie, and scientific notation from 2 ^ 53.
private meta def shortCases : List (String × String) := [
  ("0.0", "0.0"),
  ("-0.0", "-0.0"),
  ("4.9406564584124654e-324", "5.0e-324"),
  ("1.7976931348623157e308", "1.7976931348623157e308"),
  ("100.0", "100.0"),
  ("1000.0", "1.0e3"),
  ("1230.0", "1230.0"),
  ("12300.0", "1.23e4"),
  ("0.0012", "0.0012"),
  ("0.00012", "1.2e-4"),
  ("0.1", "0.1"),
  ("0.3", "0.3"),
  ("123456.0", "123456.0"),
  ("12345.678", "12345.678"),
  ("1.0e23", "1.0e23"),
  ("9.999999999999999e22", "1.0e23"),
  ("9007199254740991.0", "9007199254740991.0"),
  ("9007199254740992.0", "9.007199254740992e15"),
  ("-1230.0", "-1230.0"),
  ("2.5e-7", "2.5e-7")]
#guard shortCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«binary_to_float/1» (binary input)) == expected

#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "héllo") (.atom "utf8")) == "héllo"
#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "café") (.atom "latin1")) == "caf\xe9"
#guard rendered (Erlang.erlang.«atom_to_binary/2» (.atom "π") (.atom "latin1")) == "badarg"

/-! Atoms from binaries, checked against Erlang/OTP 29.1.2: UTF-8 without overlong forms,
surrogates, or code points above U+10FFFF, and at most 255 characters. -/

private meta def bytes (values : List Nat) : Term :=
  .bitstring ⟨(values.map UInt8.ofNat).toArray⟩ 0 (Term.Bitstring.valid_aligned _)

private meta def atomCodes : Except Exception Term → String
  | .ok (.atom name) => toString (name.toList.map Char.toNat)
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def atomCases : List (List Nat × String × String) := [
  ([], "[]", "[]"),
  ([104, 105], "[104, 105]", "[104, 105]"),
  ([0xC0, 0x80], "badarg", "[192, 128]"),
  ([0xC2, 0x80], "[128]", "[194, 128]"),
  ([0xE0, 0x9F, 0x80], "badarg", "[224, 159, 128]"),
  ([0xE0, 0xA0, 0x80], "[2048]", "[224, 160, 128]"),
  ([0xED, 0xA0, 0x80], "badarg", "[237, 160, 128]"),
  ([0xED, 0x9F, 0xBF], "[55295]", "[237, 159, 191]"),
  ([0xF0, 0x8F, 0x80, 0x80], "badarg", "[240, 143, 128, 128]"),
  ([0xF0, 0x90, 0x80, 0x80], "[65536]", "[240, 144, 128, 128]"),
  ([0xF4, 0x8F, 0xBF, 0xBF], "[1114111]", "[244, 143, 191, 191]"),
  ([0xF4, 0x90, 0x80, 0x80], "badarg", "[244, 144, 128, 128]"),
  ([0xF5, 0x80, 0x80, 0x80], "badarg", "[245, 128, 128, 128]"),
  ([0x80], "badarg", "[128]"),
  ([0xC3], "badarg", "[195]"),
  (List.replicate 256 97, "system_limit", "system_limit"),
  (List.replicate 255 97 ++ [0xFF], "system_limit", "system_limit"),
  (List.replicate 254 97 ++ [0xFF], "badarg", toString (List.replicate 254 97 ++ [255])),
  (List.replicate 1021 97, "system_limit", "system_limit"),
  ((List.replicate 300 [0xC3, 0xA9]).flatten, "system_limit", "system_limit")]

#guard atomCases.all fun (input, utf8, latin1) =>
  atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "utf8")) == utf8 &&
    atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "unicode")) == utf8 &&
    atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes input) (.atom "latin1")) == latin1

#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes (List.replicate 255 97)) (.atom "utf8")) ==
  toString (List.replicate 255 97)
#guard atomCodes (Erlang.erlang.«binary_to_atom/1» (bytes [104, 105])) == "[104, 105]"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (bytes [104]) (.atom "ascii")) == "badarg"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2» (.atom "a") (.atom "utf8")) == "badarg"
#guard atomCodes (Erlang.erlang.«binary_to_atom/2»
  (.bitstring ⟨#[128]⟩ 1 (by decide)) (.atom "utf8")) == "badarg"

theorem tuple_to_list_elements :
    Erlang.erlang.«tuple_to_list/1» (.tuple #[.atom "a", .integer 1]) =
      .ok (.cons (.atom "a") (.cons (.integer 1) .nil)) ∧
    Erlang.erlang.«tuple_to_list/1» (.tuple #[]) = .ok .nil ∧
    Erlang.erlang.«tuple_to_list/1» .nil = .error (.error (.atom "badarg")) := by
  refine ⟨rfl, rfl, rfl⟩

/-- Decimal text produced by `integer_to_binary/1` reads back as the same integer. -/
theorem integer_binary_round_trip (n : Int) :
    (Erlang.erlang.«integer_to_binary/1» (.integer n) >>= Erlang.erlang.«binary_to_integer/1») =
      .ok (.integer n) :=
  Erlang.erlang.binary_to_integer_integer_to_binary n

/-- Shortest float text produced by `float_to_binary/2` reads back as the same float. -/
theorem float_binary_round_trip (value : Lynx.Term.FiniteFloat) :
    (Erlang.erlang.«float_to_binary/2» (.float value) (.cons (.atom "short") .nil) >>=
        Erlang.erlang.«binary_to_float/1») = .ok (.float value) :=
  Erlang.erlang.binary_to_float_float_to_binary value

/-- The part spanning a whole binary is the binary itself. -/
theorem binary_part_of_whole :
    Erlang.erlang.«binary_part/3» (.bitstring ⟨#[1, 2]⟩ 0) (.integer 0) (.integer 2) =
      .ok (.bitstring ⟨#[1, 2]⟩ 0) :=
  Erlang.erlang.binary_part_whole ⟨#[1, 2]⟩

/-! ### `atom_to_list/1` properties and OTP 29.1 differential checks -/

theorem atom_to_list_total_and_codepoints (name : String) :
    ∃ codes : List Char,
      Erlang.erlang.«atom_to_list/1» (.atom name) =
        .ok (Term.list (codes.map fun c => .integer c.toNat)) ∧
      ∀ c ∈ codes, 0 ≤ (c.toNat : Int) ∧ (c.toNat : Int) ≤ 0x10ffff ∧
        ((c.toNat : Int) < 0xd800 ∨ 0xdfff < (c.toNat : Int)) :=
  Erlang.erlang.atom_to_list_codepoints name

theorem atom_to_list_rejects_non_atom {term : Term} (notAtom : ∀ name, term ≠ .atom name) :
    Erlang.erlang.«atom_to_list/1» term = .error (.error (.atom "badarg")) :=
  Erlang.erlang.atom_to_list_badarg notAtom

theorem atom_to_list_latin1_roundtrip (bytes : List UInt8)
    (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0) (short : bytes.length ≤ 255) :
    (Erlang.erlang.«binary_to_atom/2» (.bitstring ⟨bytes.toArray⟩ 0 valid) (.atom "latin1") >>=
        Erlang.erlang.«atom_to_list/1») =
      .ok (Term.list (bytes.map fun b => .integer b.toNat)) :=
  Erlang.erlang.atom_to_list_binary_to_atom_latin1 bytes valid short

theorem atom_to_list_ascii_roundtrip (name : String)
    (short : name.toList.length ≤ 255) (ascii : ∀ c ∈ name.toList, c.toNat < 128) :
    (Erlang.erlang.«atom_to_binary/1» (.atom name) >>=
        Erlang.erlang.«binary_to_atom/1» >>=
        Erlang.erlang.«atom_to_list/1») =
      Erlang.erlang.«atom_to_list/1» (.atom name) :=
  Erlang.erlang.atom_to_list_ascii_roundtrip name short ascii

theorem atom_to_list_latin1_consistent (name : String)
    (latin1 : name.toList.all (·.toNat < 256) = true) :
    ∃ bytes : List UInt8,
      Erlang.erlang.«atom_to_binary/2» (.atom name) (.atom "latin1") =
        .ok (.bitstring ⟨bytes.toArray⟩ 0 (Term.Bitstring.valid_aligned _)) ∧
      Erlang.erlang.«atom_to_list/1» (.atom name) =
        .ok (Term.list (bytes.map fun b => .integer b.toNat)) :=
  Erlang.erlang.atom_to_list_latin1_consistent name latin1

private meta def renderIntList : Except Exception Term → String
  | .ok term =>
    match Term.properList? term with
    | some elems =>
      let items := elems.mapM fun
        | .integer n => some n
        | _ => none
      match items with
      | some ints => toString ints
      | none => "invalid"
    | none => "invalid"
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def atomToListCases : List (Term × String) := [
  (.atom "", "[]"),
  (.atom "abc", "[97, 98, 99]"),
  (.atom "héllo", "[104, 233, 108, 108, 111]"),
  (.atom "π", "[960]"),
  (.atom "\u00e9", "[233]"),
  (.atom "😀", "[128512]"),
  (.integer 1, "badarg"),
  (.float ⟨false, 0, 0⟩, "badarg"),
  (Term.list [.integer 97, .integer 98, .integer 99], "badarg"),
  (.bitstring ⟨#[1]⟩ 0 (Term.Bitstring.valid_aligned _), "badarg"),
  (.nil, "badarg"),
  (.tuple #[], "badarg"),
  (.map [], "badarg"),
  (.pid [], "badarg"),
  (.reference [0], "badarg"),
  (.function false "m" "f" 0 #[], "badarg")
]

#guard atomToListCases.all fun (input, expected) =>
  renderIntList (Erlang.erlang.«atom_to_list/1» input) == expected

#guard renderIntList
    (Erlang.erlang.«binary_to_atom/2» (bytes [233]) (.atom "latin1") >>=
      Erlang.erlang.«atom_to_list/1») == "[233]"

/-! ### `list_to_bitstring/1` properties and OTP 29.1 differential checks -/

-- The `bitstring_list` grammar permits nested lists of bytes `0..255` and
-- arbitrary bitstrings, as well as improper bitstring tails, but requires a
-- list (`[]` or `[_ | _]`) at the top level.
inductive FlattensBits : Term → List Bool → Prop
  | nil : FlattensBits .nil []
  | byte_cons (value : Int) (tail : Term) (restBits : List Bool)
      (lower : 0 ≤ value) (upper : value ≤ 255)
      (rest : FlattensBits tail restBits) :
      FlattensBits (.cons (.integer value) tail)
        (Term.Bitstring.toBits ⟨#[UInt8.ofNat value.toNat]⟩ 0 ++ restBits)
  | byte_bitstring (value : Int) (bytes : ByteArray) (last : Fin 8)
      (valid : Term.Bitstring.Valid bytes last)
      (lower : 0 ≤ value) (upper : value ≤ 255) :
      FlattensBits (.cons (.integer value) (.bitstring bytes last valid))
        (Term.Bitstring.toBits ⟨#[UInt8.ofNat value.toNat]⟩ 0 ++ Term.Bitstring.toBits bytes last)
  | bitstring_cons (bytes : ByteArray) (last : Fin 8) (valid : Term.Bitstring.Valid bytes last)
      (tail : Term) (restBits : List Bool) (rest : FlattensBits tail restBits) :
      FlattensBits (.cons (.bitstring bytes last valid) tail)
        (Term.Bitstring.toBits bytes last ++ restBits)
  | bitstring_pair (a b : ByteArray) (ab bb : Fin 8)
      (va : Term.Bitstring.Valid a ab) (vb : Term.Bitstring.Valid b bb) :
      FlattensBits (.cons (.bitstring a ab va) (.bitstring b bb vb))
        (Term.Bitstring.toBits a ab ++ Term.Bitstring.toBits b bb)
  | nested_list (head tail : Term) (a b : List Bool)
      (first : FlattensBits head a) (rest : FlattensBits tail b) :
      FlattensBits (.cons head tail) (a ++ b)
  | nested_bitstring_tail (head : Term) (a : List Bool) (b : ByteArray) (bb : Fin 8)
      (vb : Term.Bitstring.Valid b bb) (first : FlattensBits head a) :
      FlattensBits (.cons head (.bitstring b bb vb)) (a ++ Term.Bitstring.toBits b bb)

theorem bitstring_list_total_and_exact (input : Term) (bits : List Bool)
    (valid : FlattensBits input bits) :
    Erlang.erlang.«list_to_bitstring/1» input = .ok (Term.Bitstring.ofBits bits) := by
  induction valid with
  | nil =>
    have hpack : Term.Bitstring.pack ([] : List Bool) = ⟨#[]⟩ := by decide
    have hzero : (⟨([] : List Bool).length % 8, Nat.mod_lt _ (by decide)⟩ : Fin 8) = 0 := rfl
    change Erlang.erlang.«list_to_bitstring/1» .nil =
      .ok (.bitstring (Term.Bitstring.pack [])
        ⟨([] : List Bool).length % 8, _⟩ (Term.Bitstring.pack_valid []))
    rw [Erlang.erlang.list_to_bitstring_nil]
    simp only [hpack, hzero]
  | byte_cons value tail restBits lower upper _ ih =>
    have hb := Erlang.erlang.list_to_bitstring_byte_cons value tail
      (Term.Bitstring.pack restBits) ⟨restBits.length % 8, Nat.mod_lt _ (by decide)⟩
      (Term.Bitstring.pack_valid restBits) lower upper ih
    simpa [Term.Bitstring.pack_toBits] using hb
  | byte_bitstring value bytes last valid lower upper =>
    exact Erlang.erlang.list_to_bitstring_byte_bitstring value bytes last valid lower upper
  | bitstring_cons bytes last valid tail restBits _ ih =>
    have hb := Erlang.erlang.list_to_bitstring_bitstring_cons bytes last valid tail
      (Term.Bitstring.pack restBits) ⟨restBits.length % 8, Nat.mod_lt _ (by decide)⟩
      (Term.Bitstring.pack_valid restBits) ih
    simpa [Term.Bitstring.pack_toBits] using hb
  | bitstring_pair a b ab bb va vb =>
    exact Erlang.erlang.list_to_bitstring_bitstring_pair a b ab bb va vb
  | nested_list head tail a b _ _ ihHead ihTail =>
    have hb := Erlang.erlang.list_to_bitstring_join head tail
      (Term.Bitstring.pack a) (Term.Bitstring.pack b)
      ⟨a.length % 8, Nat.mod_lt _ (by decide)⟩ ⟨b.length % 8, Nat.mod_lt _ (by decide)⟩
      (Term.Bitstring.pack_valid a) (Term.Bitstring.pack_valid b) ihHead ihTail
    simpa [Term.Bitstring.pack_toBits] using hb
  | nested_bitstring_tail head a b bb vb _ ihHead =>
    have hb := Erlang.erlang.list_to_bitstring_cons_bitstring_tail head
      (Term.Bitstring.pack a) b ⟨a.length % 8, Nat.mod_lt _ (by decide)⟩ bb
      (Term.Bitstring.pack_valid a) vb ihHead
    simpa [Term.Bitstring.pack_toBits] using hb

theorem iodata_list_agrees_with_bitstring_list (input : Term) (bytes : ByteArray)
    (isList : input = .nil ∨ ∃ head tail, input = .cons head tail)
    (valid : Flattens input bytes) :
    Erlang.erlang.«list_to_bitstring/1» input =
      .ok (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) :=
  Erlang.erlang.list_to_bitstring_of_iolist_to_binary input
    (.bitstring bytes 0 (Term.Bitstring.valid_aligned bytes)) isList
    (iodata_total_and_exact input bytes valid)

theorem list_to_bitstring_rejects_top_level_bitstring (bytes : ByteArray) (last : Fin 8)
    (valid : Term.Bitstring.Valid bytes last) :
    Erlang.erlang.«list_to_bitstring/1» (.bitstring bytes last valid) =
      .error (.error (.atom "badarg")) :=
  Erlang.erlang.list_to_bitstring_not_list (.bitstring bytes last valid)
    (by simp) (fun _ _ => by simp)

theorem list_to_bitstring_rejects_improper_int_tail (head : Term) (n : Int) :
    Erlang.erlang.«list_to_bitstring/1» (.cons head (.integer n)) =
      .error (.error (.atom "badarg")) :=
  Erlang.erlang.list_to_bitstring_invalid_tail head (.integer n)
    (by simp) (fun _ _ => by simp) (fun _ _ _ => by simp)

theorem list_to_bitstring_rejects_out_of_range_byte (byte : Int) (tail : Term)
    (outOfRange : byte < 0 ∨ 255 < byte) :
    Erlang.erlang.«list_to_bitstring/1» (.cons (.integer byte) tail) =
      .error (.error (.atom "badarg")) :=
  Erlang.erlang.list_to_bitstring_invalid_byte byte tail outOfRange

private meta def bitstringTerm (values : List Nat) (lastBits : Fin 8)
    (valid : Term.Bitstring.Valid ⟨(values.map UInt8.ofNat).toArray⟩ lastBits := by decide) : Term :=
  .bitstring ⟨(values.map UInt8.ofNat).toArray⟩ lastBits valid

private meta def renderBitstringResult : Except Exception Term → String
  | .ok (.bitstring bs lastBits _) =>
    s!"ok:{bs.toList.map UInt8.toNat}:{lastBits.val}:{Term.Bitstring.bitSize bs lastBits}"
  | .error (.error (.atom error)) => error
  | _ => "invalid"

private meta def listToBitstringCases : List (Term × String) := [
  (.nil, "ok:[]:0:0"),
  (Term.list [.integer 1, .integer 2, .integer 255], "ok:[1, 2, 255]:0:24"),
  (Term.list [.integer 0], "ok:[0]:0:8"),
  (Term.list [Term.list [.integer 1], Term.list [.integer 2, Term.list [.integer 3]]], "ok:[1, 2, 3]:0:24"),
  (Term.list [.nil, Term.list [.nil]], "ok:[]:0:0"),
  (Term.list [bitstringTerm [1, 2] 0, .integer 3], "ok:[1, 2, 3]:0:24"),
  -- <<1:3>> = 1 <<< 5 = 32, <<2:5>> = 2 <<< 3 = 16; concatenated = 001_00010 = 34
  (Term.list [bitstringTerm [32] 3, bitstringTerm [16] 5], "ok:[34]:0:8"),
  -- [1, <<3:2>>] => <<1, 3:2>> (10 bits)
  (Term.list [.integer 1, bitstringTerm [192] 2], "ok:[1, 192]:2:10"),
  -- [<<5:3>>, <<3:2>>] => <<23:5>> (5 bits)
  (Term.list [bitstringTerm [160] 3, bitstringTerm [192] 2], "ok:[184]:5:5"),
  -- Improper bitstring tails
  (.cons (.integer 1) (bitstringTerm [2, 3] 0), "ok:[1, 2, 3]:0:24"),
  (.cons (.integer 1) (bitstringTerm [192] 2), "ok:[1, 192]:2:10"),
  (.cons (bitstringTerm [160] 3) (bitstringTerm [192] 2), "ok:[184]:5:5"),
  (Term.list [.cons (.integer 1) (bitstringTerm [192] 2), bitstringTerm [128] 1], "ok:[1, 224]:3:11"),
  (Term.list [bitstringTerm [] 0, bitstringTerm [128] 1, bitstringTerm [] 0], "ok:[128]:1:1"),
  (Term.list [bitstringTerm [32] 3, .integer 255], "ok:[63, 224]:3:11"),
  (Term.list [bitstringTerm [32] 3, bitstringTerm [255] 0], "ok:[63, 224]:3:11"),
  (Term.list [Term.list [bitstringTerm [32] 3], Term.list [.integer 255]], "ok:[63, 224]:3:11"),
  (.cons (.integer 1) (bitstringTerm [] 0), "ok:[1]:0:8"),
  (.cons (Term.list [.integer 1]) (bitstringTerm [192] 2), "ok:[1, 192]:2:10"),
  (.cons .nil (bitstringTerm [] 0), "ok:[]:0:0"),
  -- [[[<<1:1>>] | <<2:2>>] | <<3:3>>] => <<51:6>> ([204], lastBits=6)
  (.cons (.cons (Term.list [bitstringTerm [128] 1]) (bitstringTerm [128] 2)) (bitstringTerm [96] 3),
    "ok:[204]:6:6"),
  (Term.list [bitstringTerm [128] 1], "ok:[128]:1:1"),
  (.cons (.integer 1) (.cons (.integer 2) (bitstringTerm [192] 2)), "ok:[1, 2, 192]:2:18"),
  (.cons (bitstringTerm [128] 1) (bitstringTerm [] 0), "ok:[128]:1:1"),
  (Term.list [.nil, Term.list [.cons (.cons .nil (bitstringTerm [] 0)) (bitstringTerm [] 0)]], "ok:[]:0:0"),
  (Term.list [.integer 97, .integer 98, .integer 99], "ok:[97, 98, 99]:0:24"),
  -- Errors (badarg)
  (bitstringTerm [] 0, "badarg"),
  (bitstringTerm [1, 2] 0, "badarg"),
  (bitstringTerm [192] 2, "badarg"),
  (.integer 42, "badarg"),
  (.atom "foo", "badarg"),
  (.tuple #[.integer 1], "badarg"),
  (.float ⟨false, 0, 0⟩, "badarg"),
  (.map [], "badarg"),
  (.cons (.integer 1) (.integer 2), "badarg"),
  (.cons (.integer 1) (.atom "foo"), "badarg"),
  (.cons (.integer 1) (.integer 255), "badarg"),
  (.cons (Term.list [.integer 1]) (.integer 255), "badarg"),
  (.cons (.integer 1) (.cons (.integer 2) (.integer 3)), "badarg"),
  (.cons (bitstringTerm [128] 1) (.integer 0), "badarg"),
  (Term.list [.cons (.integer 1) (.integer 2), .integer 3], "badarg"),
  (Term.list [.cons (.integer 1) (.integer 2)], "badarg"),
  (Term.list [.integer (-1)], "badarg"),
  (Term.list [.integer 256], "badarg"),
  (Term.list [.integer 1, .integer 256], "badarg"),
  (.cons (.integer (-1)) (bitstringTerm [] 0), "badarg"),
  (.cons (.integer 256) (bitstringTerm [] 0), "badarg"),
  (Term.list [.float ⟨false, 0, 0⟩], "badarg"),
  (Term.list [.atom "a"], "badarg")
]

#guard listToBitstringCases.all fun (input, expected) =>
  renderBitstringResult (Erlang.erlang.«list_to_bitstring/1» input) == expected

/-! ### `list_to_tuple/1` properties and OTP 29.1 differential checks -/

theorem list_to_tuple_tuple_to_list (elements : Array Term) :
    (Erlang.erlang.«tuple_to_list/1» (.tuple elements) >>= Erlang.erlang.«list_to_tuple/1») =
      .ok (.tuple elements) :=
  Erlang.erlang.list_to_tuple_tuple_to_list elements

theorem tuple_to_list_list_to_tuple (elements : List Term) :
    (Erlang.erlang.«list_to_tuple/1» (Term.list elements) >>= Erlang.erlang.«tuple_to_list/1») =
      .ok (Term.list elements) :=
  Erlang.erlang.tuple_to_list_list_to_tuple elements

theorem list_to_tuple_rejects_improper_or_non_list {value : Term}
    (improper : Term.properList? value = none) :
    Erlang.erlang.«list_to_tuple/1» value = .error (.error (.atom "badarg")) :=
  Erlang.erlang.list_to_tuple_badarg improper

private meta def tupleMatches : Except Exception Term → Option Term → Bool
  | .ok (.tuple elems), some expected =>
    match Erlang.erlang.«=:=/2» (.tuple elems) expected with
    | .ok (.atom "true") => true
    | _ => false
  | .error (.error (.atom "badarg")), none => true
  | _, _ => false

private meta def listToTupleCases : List (Term × Option Term) := [
  (.nil, some (.tuple #[])),
  (Term.list [.integer 1], some (.tuple #[.integer 1])),
  (Term.list [.atom "a", Term.list [.integer 1, .integer 2], .tuple #[.atom "b", .integer 3]],
    some (.tuple #[.atom "a", Term.list [.integer 1, .integer 2], .tuple #[.atom "b", .integer 3]])),
  (.cons (.atom "a") (.atom "b"), none),
  (.cons (.atom "a") (.cons (.atom "b") (.atom "c")), none),
  (.integer 1, none),
  (.atom "foo", none),
  (.tuple #[.integer 1, .integer 2], none),
  (bitstringTerm [97, 98, 99] 0, none),
  (.map [], none)
]

#guard listToTupleCases.all fun (input, expected) =>
  tupleMatches (Erlang.erlang.«list_to_tuple/1» input) expected

/-! ### `iolist_size/1` properties and OTP 29.1 differential checks -/

theorem iolist_size_eq_byte_size_iolist_to_binary (value : Term) :
    Erlang.erlang.«iolist_size/1» value =
      (Erlang.erlang.«iolist_to_binary/1» value >>= Erlang.erlang.«byte_size/1») :=
  Erlang.erlang.iolist_size_eq_byte_size_iolist_to_binary value

theorem iolist_size_of_flattens (input : Term) (bytes : ByteArray) (valid : Flattens input bytes) :
    Erlang.erlang.«iolist_size/1» input = .ok (.integer bytes.size) := by
  rw [iolist_size_eq_byte_size_iolist_to_binary, iodata_total_and_exact input bytes valid]
  rfl

private meta def iolistSizeCases : List (Term × String) := [
  (.nil, "0"),
  (bitstringTerm [] 0, "0"),
  (bitstringTerm [97, 98, 99] 0, "3"),
  (Term.list [.integer 0, .integer 255, bitstringTerm [97, 98, 99] 0,
    Term.list [bitstringTerm [] 0, Term.list [.integer 65, .integer 66]]], "7"),
  (.cons (.integer 1) (.cons (.integer 2) (bitstringTerm [120, 121, 122] 0)), "5"),
  (.cons (.integer 1) (bitstringTerm [] 0), "1"),
  (bitstringTerm [32] 3, "badarg"),
  (Term.list [bitstringTerm [32] 3], "badarg"),
  (.cons (.integer 1) (bitstringTerm [32] 3), "badarg"),
  (.cons (.integer 1) (.integer 2), "badarg"),
  (.cons (.integer 1) (.integer 65), "badarg"),
  (.cons (.integer 1) (.atom "foo"), "badarg"),
  (Term.list [.integer (-1)], "badarg"),
  (Term.list [.integer 256], "badarg"),
  (Term.list [.float ⟨false, 0, 0⟩], "badarg"),
  (Term.list [.atom "foo"], "badarg"),
  (.integer 65, "badarg"),
  (.atom "foo", "badarg"),
  (.tuple #[bitstringTerm [97] 0], "badarg")
]

#guard iolistSizeCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«iolist_size/1» input) == expected &&
    rendered (Erlang.erlang.«iolist_to_binary/1» input >>= Erlang.erlang.«byte_size/1») == expected

/-! ### `list_to_integer/1` properties and OTP 29.1 differential checks -/

theorem list_to_integer_agrees_with_binary_to_integer (bytes : List UInt8)
    (valid : Term.Bitstring.Valid ⟨bytes.toArray⟩ 0) :
    Erlang.erlang.«list_to_integer/1» (Term.list (bytes.map fun b => .integer b.toNat)) =
      Erlang.erlang.«binary_to_integer/1» (.bitstring ⟨bytes.toArray⟩ 0 valid) :=
  Erlang.erlang.list_to_integer_eq_binary_to_integer bytes valid

theorem list_to_integer_roundtrip (n : Int) :
    (Erlang.erlang.«integer_to_binary/1» (.integer n) >>= fun
      | .bitstring bytes 0 _ =>
        Erlang.erlang.«list_to_integer/1» (Term.list (bytes.toList.map fun b => .integer b.toNat))
      | _ => .error (.error (.atom "badarg"))) = .ok (.integer n) :=
  Erlang.erlang.list_to_integer_integer_to_binary n

private meta def charList (text : String) : Term :=
  Term.list (text.toList.map fun c => .integer c.toNat)

private meta def listToIntegerCases : List (Term × String) := [
  (charList "0", "0"),
  (charList "+12", "12"),
  (charList "-12", "-12"),
  (charList "+0", "0"),
  (charList "-0", "0"),
  (charList "007", "7"),
  (charList "-007", "-7"),
  (charList "123456789012345678901234567890", "123456789012345678901234567890"),
  (charList "-123456789012345678901234567890", "-123456789012345678901234567890"),
  (.nil, "badarg"),
  (charList "+", "badarg"),
  (charList "-", "badarg"),
  (charList "--1", "badarg"),
  (charList "+-1", "badarg"),
  (charList " 1", "badarg"),
  (charList "1 ", "badarg"),
  (charList "1_000", "badarg"),
  (charList "1.0", "badarg"),
  (charList "0x10", "badarg"),
  (Term.list [.integer 256], "badarg"),
  (Term.list [.integer 233], "badarg"),
  (Term.list [.integer (-1)], "badarg"),
  (Term.list [.integer 0], "badarg"),
  (Term.list [.integer 47], "badarg"),
  (Term.list [.integer 58], "badarg"),
  (Term.list [.float ⟨false, 0, 0⟩], "badarg"),
  (.cons (.integer 49) (.integer 50), "badarg"),
  (.cons (.integer 49) (.integer 0), "badarg"),
  (binary "123", "badarg"),
  (.integer 123, "badarg"),
  (.atom "a123", "badarg")
]

#guard listToIntegerCases.all fun (input, expected) =>
  rendered (Erlang.erlang.«list_to_integer/1» input) == expected

/-! ### `integer_to_binary/2` properties and OTP 29.1 differential checks -/

theorem integer_to_binary_2_base10_eq (n : Int) :
    Erlang.erlang.«integer_to_binary/2» (.integer n) (.integer 10) =
      Erlang.erlang.«integer_to_binary/1» (.integer n) :=
  Erlang.erlang.integer_to_binary_2_base10 n

theorem integer_to_binary_2_rejects_bad_base (value : Term) {base : Int}
    (outOfRange : base < 2 ∨ 36 < base) :
    Erlang.erlang.«integer_to_binary/2» value (.integer base) = .error (.error (.atom "badarg")) :=
  Erlang.erlang.integer_to_binary_2_bad_base value outOfRange

private meta def integerToBinary2Cases : List (Term × Term × String) := [
  (.integer 0, .integer 2, "0"),
  (.integer 0, .integer 10, "0"),
  (.integer 0, .integer 36, "0"),
  (.integer 255, .integer 2, "11111111"),
  (.integer 255, .integer 16, "FF"),
  (.integer 1295, .integer 36, "ZZ"),
  (.integer (-5), .integer 2, "-101"),
  (.integer (-255), .integer 16, "-FF"),
  (.integer (-35), .integer 36, "-Z"),
  (.integer 123456789012345678901234567890, .integer 36, "BYW97UM9S91DLZ68TSI"),
  (.integer 10, .integer 1, "badarg"),
  (.integer 10, .integer 0, "badarg"),
  (.integer 10, .integer (-2), "badarg"),
  (.integer 10, .integer 37, "badarg"),
  (.float ⟨false, 0, 0⟩, .integer 10, "badarg"),
  (.atom "foo", .integer 10, "badarg"),
  (.integer 10, .float ⟨false, 0, 0⟩, "badarg"),
  (.integer 10, .atom "hex", "badarg"),
  (.atom "foo", .integer 1, "badarg")
]

#guard integerToBinary2Cases.all fun (n, base, expected) =>
  rendered (Erlang.erlang.«integer_to_binary/2» n base) == expected

end LynxTest.Modules.Conversions

run_cmd do
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Conversions
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.erlang.Conversions
