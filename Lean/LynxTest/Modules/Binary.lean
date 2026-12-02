module

import Lynx.Modules.Erlang.binary
import Lynx.Modules.Erlang.erlang
meta import Lynx.Modules.Erlang.binary
meta import LynxTest.ProofAudit

namespace LynxTest.Modules.Binary
open Lynx

private meta def unalignedSample : Term :=
  .bitstring ⟨#[0x80]⟩ 3 (by decide)

/-- `copy/1` is the identity on every aligned binary. -/
theorem copy_one_identity (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0) :
    Erlang.binary.«copy/1» (.bitstring bytes 0 valid) = .ok (.bitstring bytes 0 valid) :=
  Erlang.binary.copy_aligned bytes valid

/-- `copy/2` handles `0`, `1`, and `n + 1` copies, agreeing with `copy/1` at `1`. -/
theorem copy_two_zero_and_succ (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0) (n : Nat) :
    Erlang.binary.«copy/2» (.bitstring bytes 0 valid) (.integer 0) =
      .ok (.bitstring ⟨#[]⟩ 0 (Term.Bitstring.valid_aligned _)) ∧
    Erlang.binary.«copy/2» (.bitstring bytes 0 valid) (.integer 1) =
      Erlang.binary.«copy/1» (.bitstring bytes 0 valid) ∧
    ∃ rest : ByteArray,
      Erlang.binary.«copy/2» (.bitstring bytes 0 valid) (.integer n) =
        .ok (.bitstring rest 0 (Term.Bitstring.valid_aligned _)) ∧
      Erlang.binary.«copy/2» (.bitstring bytes 0 valid) (.integer ((n + 1 : Nat) : Int)) =
        .ok (.bitstring (bytes ++ rest) 0 (Term.Bitstring.valid_aligned _)) :=
  ⟨Erlang.binary.copy_two_zero bytes valid,
   (Erlang.binary.copy_one_eq_copy_two _).symm,
   Erlang.binary.copy_two_succ bytes valid n⟩

/-- `byte_size/1` of `copy/2` equals `n * bytes.size` for every aligned binary and count `n`. -/
theorem copy_two_byte_size (bytes : ByteArray) (valid : Term.Bitstring.Valid bytes 0) (n : Nat) :
    (Erlang.binary.«copy/2» (.bitstring bytes 0 valid) (.integer n) >>= Erlang.erlang.«byte_size/1») =
      .ok (.integer (n * bytes.size)) := by
  obtain ⟨copied, eqCopy, eqSize⟩ := Erlang.binary.copy_two_size bytes valid n
  rw [eqCopy, Except.ok_bind, Erlang.erlang.«byte_size/1», eqSize, Int.natCast_mul]

/-- `copy/1` and `copy/2` reject negative counts, non-integers, unaligned bitstrings, and non-binaries with `badarg`. -/
theorem copy_badarg :
    (∀ bytes (lastBits : Fin 8), lastBits ≠ 0 → ∀ valid,
      Erlang.binary.«copy/1» (.bitstring bytes lastBits valid) = .error (.error (.atom "badarg"))) ∧
    (∀ subject, (∀ bytes lastBits valid, subject ≠ .bitstring bytes lastBits valid) →
      Erlang.binary.«copy/1» subject = .error (.error (.atom "badarg"))) ∧
    (∀ subject (n : Int), n < 0 →
      Erlang.binary.«copy/2» subject (.integer n) = .error (.error (.atom "badarg"))) ∧
    (∀ subject count, (∀ n, count ≠ .integer n) →
      Erlang.binary.«copy/2» subject count = .error (.error (.atom "badarg"))) ∧
    (∀ bytes (lastBits : Fin 8), lastBits ≠ 0 → ∀ valid count,
      Erlang.binary.«copy/2» (.bitstring bytes lastBits valid) count = .error (.error (.atom "badarg"))) ∧
    (∀ subject count, (∀ bytes lastBits valid, subject ≠ .bitstring bytes lastBits valid) →
      Erlang.binary.«copy/2» subject count = .error (.error (.atom "badarg"))) :=
  ⟨fun bytes lastBits unaligned valid => Erlang.binary.copy_unaligned bytes lastBits unaligned valid,
   fun subject h => Erlang.binary.copy_nonbinary subject h,
   fun subject n neg => Erlang.binary.copy_two_negative subject n neg,
   fun subject count h => Erlang.binary.copy_two_noninteger subject count h,
   fun bytes lastBits unaligned valid count => Erlang.binary.copy_two_unaligned bytes lastBits unaligned valid count,
   fun subject count h => Erlang.binary.copy_two_nonbinary subject count h⟩

private meta def bin (text : String) : Term :=
  .bitstring text.toUTF8 0 (Term.Bitstring.valid_aligned _)

private meta def bins (texts : List String) : Term := Term.list (texts.map bin)

private meta def badarg : Except Exception Term := .error (.error (.atom "badarg"))

private meta def global : Term := Term.list [.atom "global"]

private meta def scope (start length : Int) : Term :=
  .tuple #[.atom "scope", .tuple #[.integer start, .integer length]]

private meta def same (left right : Except Exception Term) : Bool :=
  match left, right with
  | .ok a, .ok b => Term.equalExact (Term.fuel a b) a b
  | .error (.error a), .error (.error b) => Term.equalExact (Term.fuel a b) a b
  | _, _ => false

-- Expected values come from Erlang/OTP 29.1.2.
private meta def splitCases : List ((Term × Term × Term) × Except Exception Term) := [
  ((bin "a&b&c", bin "&", .nil), .ok (bins ["a", "b&c"])),
  ((bin "a&b&c", bin "&", global), .ok (bins ["a", "b", "c"])),
  ((bin "&a&&b&", bin "&", global), .ok (bins ["", "a", "", "b", ""])),
  ((bin "&a&&b&", bin "&", Term.list [.atom "global", .atom "trim"]), .ok (bins ["", "a", "", "b"])),
  ((bin "&a&&b&", bin "&", Term.list [.atom "global", .atom "trim_all"]), .ok (bins ["a", "b"])),
  ((bin "abc", bin "&", global), .ok (bins ["abc"])),
  ((bin "", bin "&", global), .ok (bins [""])),
  ((bin "", bin "&", Term.list [.atom "global", .atom "trim"]), .ok .nil),
  ((bin "a,b,c", bin ",", Term.list [scope 2 3]), .ok (bins ["a,b", "c"])),
  ((bin "a,b,c", bin ",", Term.list [scope 2 3, .atom "global"]), .ok (bins ["a,b", "c"])),
  ((bin "a,b,c", bin ",", Term.list [scope 4 (-3), .atom "global"]), .ok (bins ["a", "b", "c"])),
  ((bin "abcab", bins ["a", "ab"], global), .ok (bins ["", "c", ""])),
  ((bin "abc", bin "", .nil), badarg),
  ((bin "abc", .nil, .nil), badarg),
  ((bin "abc", bin "b", Term.list [scope 2 5]), badarg),
  ((bin "abc", bin "b", Term.list [.atom "bad"]), badarg)]

#guard splitCases.all fun ((subject, pattern, options), expected) =>
  same (Erlang.binary.«split/3» subject pattern options) expected

#guard same (Erlang.binary.«split/2» (bin "k=v=w") (bin "=")) (.ok (bins ["k", "v=w"]))

-- Big-endian bytes, at least one, from Erlang/OTP 29.1.2.
private meta def unsignedCases : List (Int × Except Exception Term) := [
  (0, .ok (.bitstring ⟨#[0]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (255, .ok (.bitstring ⟨#[255]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (256, .ok (.bitstring ⟨#[1, 0]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (2 ^ 64 + 5, .ok (.bitstring ⟨#[1, 0, 0, 0, 0, 0, 0, 0, 5]⟩ 0 (Term.Bitstring.valid_aligned _))),
  (-1, badarg)]

#guard unsignedCases.all fun (input, expected) => same (Erlang.binary.«encode_unsigned/1» (.integer input)) expected
#guard same (Erlang.binary.«encode_unsigned/1» (.atom "a")) badarg

private meta def matchCases : List ((Term × Term × Term) × Except Exception Term) := [
  ((bin "a[b]", bin "[", .nil), .ok (.tuple #[.integer 1, .integer 1])),
  ((bin "ab", bin "[", .nil), .ok (.atom "nomatch")),
  ((bin "abcab", bins ["a", "ab"], .nil), .ok (.tuple #[.integer 0, .integer 2])),
  ((bin "abcab", bin "ab", Term.list [scope 1 4]), .ok (.tuple #[.integer 3, .integer 2])),
  ((bin "abcab", bin "ab", Term.list [scope 1 3]), .ok (.atom "nomatch"))]

#guard matchCases.all fun ((subject, pattern, options), expected) =>
  same (Erlang.binary.«match/3» subject pattern options) expected

#guard same (Erlang.binary.«last/1» (bin "ab]")) (.ok (.integer 93))
#guard same (Erlang.binary.«last/1» (bin "")) badarg

private meta def floatZero : Term := .float ⟨false, ⟨0, by decide⟩, ⟨0, by decide⟩⟩
private meta def floatTwo : Term := .float ⟨false, ⟨1024, by decide⟩, ⟨0, by decide⟩⟩

-- Expected values come from Erlang/OTP 29.1.
private meta def copy1Cases : List (Term × Except Exception Term) := [
  (bin "abc", .ok (bin "abc")),
  (bin "", .ok (bin "")),
  (unalignedSample, badarg),
  (.integer 123, badarg),
  (.atom "foo", badarg)]

#guard copy1Cases.all fun (subject, expected) =>
  same (Erlang.binary.«copy/1» subject) expected

private meta def copy2Cases : List ((Term × Term) × Except Exception Term) := [
  ((bin "", .integer 0), .ok (bin "")),
  ((bin "", .integer 3), .ok (bin "")),
  ((bin "ab", .integer 0), .ok (bin "")),
  ((bin "ab", .integer 1), .ok (bin "ab")),
  ((bin "ab", .integer 3), .ok (bin "ababab")),
  ((bin "ab", .integer (-1)), badarg),
  ((bin "", .integer (-1)), badarg),
  ((bin "ab", floatTwo), badarg),
  ((bin "ab", floatZero), badarg),
  ((bin "ab", .atom "a"), badarg),
  ((unalignedSample, .integer 0), badarg),
  ((unalignedSample, .integer 2), badarg),
  ((.integer 123, .integer 0), badarg),
  ((.integer 123, .integer (-1)), badarg)]

#guard copy2Cases.all fun ((subject, count), expected) =>
  same (Erlang.binary.«copy/2» subject count) expected

end LynxTest.Modules.Binary

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Modules.Erlang.binary
  LynxTest.ProofAudit.checkModule `LynxTest.Modules.Binary
