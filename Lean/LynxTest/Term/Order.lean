module

import Lynx
import Lynx.Modules.Erlang.erlang
meta import LynxTest.ProofAudit

namespace LynxTest.Term.Order
open Lynx Lean.Order

-- Exercise recursion under bind through the ordinary public proof interface.
private def count (n : Nat) : Result :=
  if n = 0 then .ok (.integer 0)
  else do
    let value ← count (n - 1)
    Result.ofExcept (Erlang.erlang.«+/2» value (.integer 1))
partial_fixpoint monotonicity by
  intro f g below n
  dsimp only
  split
  · exact PartialOrder.rel_refl
  · exact Result.bind_mono_left _ (below _)

theorem count_returns (n : Nat) : count n = .ok (.integer n) := by
  induction n with
  | zero => rw [count.eq_def]; simp
  | succ n ih => rw [count.eq_def]; simp [ih]

private def diverge : Result := diverge
partial_fixpoint monotonicity by
  intro f g below
  exact below

-- A diverging fixed point cannot manufacture a successful return.
theorem diverge_not_success (value : Term) : diverge ≠ .ok value := by
  have post : ∀ value, diverge = .ok value → False := by
    apply diverge.fixpoint_induct (motive := fun computation => ∀ value, computation = .ok value → False)
    · exact Result.admissible_success (fun _ => False)
    · intro approximation ih
      exact ih
  exact post value

-- Chunked >=100-arm literal integer match with recursive `partial_fixpoint` fallback
-- must elaborate under default 200_000 heartbeats.
private def chunkedLookup (x : Term) : Except Lynx.Exception Term :=
  match x with
  | .integer 0 => pure (.integer 0)
  | .integer 1 => pure (.integer 1)
  | .integer 2 => pure (.integer 2)
  | .integer 3 => pure (.integer 3)
  | .integer 4 => pure (.integer 4)
  | .integer 5 => pure (.integer 5)
  | .integer 6 => pure (.integer 6)
  | x =>
    match x with
    | .integer 7 => pure (.integer 7)
    | .integer 8 => pure (.integer 8)
    | .integer 9 => pure (.integer 9)
    | .integer 10 => pure (.integer 10)
    | .integer 11 => pure (.integer 11)
    | .integer 12 => pure (.integer 12)
    | .integer 13 => pure (.integer 13)
    | x =>
      match x with
      | .integer 14 => pure (.integer 14)
      | .integer 15 => pure (.integer 15)
      | .integer 16 => pure (.integer 16)
      | .integer 17 => pure (.integer 17)
      | .integer 18 => pure (.integer 18)
      | .integer 19 => pure (.integer 19)
      | .integer 20 => pure (.integer 20)
      | x =>
        match x with
        | .integer 21 => pure (.integer 21)
        | .integer 22 => pure (.integer 22)
        | .integer 23 => pure (.integer 23)
        | .integer 24 => pure (.integer 24)
        | .integer 25 => pure (.integer 25)
        | .integer 26 => pure (.integer 26)
        | .integer 27 => pure (.integer 27)
        | x =>
          match x with
          | .integer 28 => pure (.integer 28)
          | .integer 29 => pure (.integer 29)
          | .integer 30 => pure (.integer 30)
          | .integer 31 => pure (.integer 31)
          | .integer 32 => pure (.integer 32)
          | .integer 33 => pure (.integer 33)
          | .integer 34 => pure (.integer 34)
          | x =>
            match x with
            | .integer 35 => pure (.integer 35)
            | .integer 36 => pure (.integer 36)
            | .integer 37 => pure (.integer 37)
            | .integer 38 => pure (.integer 38)
            | .integer 39 => pure (.integer 39)
            | .integer 40 => pure (.integer 40)
            | .integer 41 => pure (.integer 41)
            | x =>
              match x with
              | .integer 42 => pure (.integer 42)
              | .integer 43 => pure (.integer 43)
              | .integer 44 => pure (.integer 44)
              | .integer 45 => pure (.integer 45)
              | .integer 46 => pure (.integer 46)
              | .integer 47 => pure (.integer 47)
              | .integer 48 => pure (.integer 48)
              | x =>
                match x with
                | .integer 49 => pure (.integer 49)
                | .integer 50 => pure (.integer 50)
                | .integer 51 => pure (.integer 51)
                | .integer 52 => pure (.integer 52)
                | .integer 53 => pure (.integer 53)
                | .integer 54 => pure (.integer 54)
                | .integer 55 => pure (.integer 55)
                | x =>
                  match x with
                  | .integer 56 => pure (.integer 56)
                  | .integer 57 => pure (.integer 57)
                  | .integer 58 => pure (.integer 58)
                  | .integer 59 => pure (.integer 59)
                  | .integer 60 => pure (.integer 60)
                  | .integer 61 => pure (.integer 61)
                  | .integer 62 => pure (.integer 62)
                  | x =>
                    match x with
                    | .integer 63 => pure (.integer 63)
                    | .integer 64 => pure (.integer 64)
                    | .integer 65 => pure (.integer 65)
                    | .integer 66 => pure (.integer 66)
                    | .integer 67 => pure (.integer 67)
                    | .integer 68 => pure (.integer 68)
                    | .integer 69 => pure (.integer 69)
                    | x =>
                      match x with
                      | .integer 70 => pure (.integer 70)
                      | .integer 71 => pure (.integer 71)
                      | .integer 72 => pure (.integer 72)
                      | .integer 73 => pure (.integer 73)
                      | .integer 74 => pure (.integer 74)
                      | .integer 75 => pure (.integer 75)
                      | .integer 76 => pure (.integer 76)
                      | x =>
                        match x with
                        | .integer 77 => pure (.integer 77)
                        | .integer 78 => pure (.integer 78)
                        | .integer 79 => pure (.integer 79)
                        | .integer 80 => pure (.integer 80)
                        | .integer 81 => pure (.integer 81)
                        | .integer 82 => pure (.integer 82)
                        | .integer 83 => pure (.integer 83)
                        | x =>
                          match x with
                          | .integer 84 => pure (.integer 84)
                          | .integer 85 => pure (.integer 85)
                          | .integer 86 => pure (.integer 86)
                          | .integer 87 => pure (.integer 87)
                          | .integer 88 => pure (.integer 88)
                          | .integer 89 => pure (.integer 89)
                          | .integer 90 => pure (.integer 90)
                          | x =>
                            match x with
                            | .integer 91 => pure (.integer 91)
                            | .integer 92 => pure (.integer 92)
                            | .integer 93 => pure (.integer 93)
                            | .integer 94 => pure (.integer 94)
                            | .integer 95 => pure (.integer 95)
                            | .integer 96 => pure (.integer 96)
                            | .integer 97 => pure (.integer 97)
                            | x =>
                              match x with
                              | .integer 98 => pure (.integer 98)
                              | .integer 99 => pure (.integer 99)
                              | .integer 100 => pure (.integer 100)
                              | .integer 101 => pure (.integer 101)
                              | .integer 102 => pure (.integer 102)
                              | .integer 103 => pure (.integer 103)
                              | .integer 104 => pure (.integer 104)
                              | x =>
                                Lynx.Except.guard (Erlang.erlang.«>/2» x (.integer 104))
                                  (fun _ => do
                                    let sub ← Erlang.erlang.«-/2» x (.integer 1)
                                    let prev ← chunkedLookup sub
                                    Erlang.erlang.«+/2» prev (.integer 1))
                                  (fun _ => .error (.error (.atom "function_clause")))
partial_fixpoint

theorem chunkedLookup_early : chunkedLookup (.integer 3) = .ok (.integer 3) := by
  rw [chunkedLookup.eq_def]
  rfl

theorem chunkedLookup_past_chunk_12 : chunkedLookup (.integer 100) = .ok (.integer 100) := by
  rw [chunkedLookup.eq_def]
  rfl

theorem chunkedLookup_last_literal : chunkedLookup (.integer 104) = .ok (.integer 104) := by
  rw [chunkedLookup.eq_def]
  rfl

theorem chunkedLookup_recursive (n : Nat) :
    chunkedLookup (.integer (104 + (n : Int))) = .ok (.integer (104 + (n : Int))) := by
  induction n with
  | zero => exact chunkedLookup_last_literal
  | succ n ih =>
    rw [chunkedLookup.eq_def]
    iterate 15 (split <;> try (simp only [Term.integer.injEq] at *; omega))
    have hgt : (104 : Int) < 104 + ((n : Int) + 1) := by omega
    have hsub : (104 + ((n : Int) + 1)) - 1 = 104 + (n : Int) := by omega
    simp [Erlang.erlang.«>/2», Ordering.isGT_iff_eq_gt, Int.compare_eq_gt, hgt,
      hsub, ih, Erlang.erlang.«+/2»]
    omega

theorem chunkedLookup_step : chunkedLookup (.integer 106) = .ok (.integer 106) :=
  chunkedLookup_recursive 2

theorem chunkedLookup_rejected :
    chunkedLookup (.integer (-1)) = .error (.error (.atom "function_clause")) := by
  rw [chunkedLookup.eq_def]
  simp [Erlang.erlang.«>/2», Ordering.isGT_iff_eq_gt, Int.compare_eq_gt]

/-- Sequential `partial_fixpoint` loop: recursive call appears on the RHS of
`bind` after `Process.get/1` and `Process.put/2`, exercising `MonoBind @Sequential`. -/
private def seqAccumulate (d : Dispatcher) (x : Term) : Sequential Term :=
  Sequential.guard (Sequential.ofExcept (Erlang.erlang.«is_integer/1» x))
    (fun _ =>
      Sequential.guard (Sequential.ofExcept (Erlang.erlang.«>/2» x (.integer 0)))
        (fun _ => do
          let prev ← Erlang.erlang.«get/1» d (.atom "acc")
          let cur ← Sequential.ofExcept (match prev with
            | .integer k => .ok (.integer k)
            | _ => .ok (.integer 0))
          let nextAcc ← Sequential.ofExcept (Erlang.erlang.«+/2» cur x)
          let _ ← Erlang.erlang.«put/2» d (.atom "acc") nextAcc
          let sub ← Sequential.ofExcept (Erlang.erlang.«-/2» x (.integer 1))
          let rest ← seqAccumulate d sub
          Sequential.ofExcept (Erlang.erlang.«+/2» rest (.integer 1)))
        (fun _ => Erlang.erlang.«get/1» d (.atom "acc")))
    (fun _ => Sequential.error (.error (.atom "badarg")))
partial_fixpoint

theorem seqAccumulate_three :
    Lynx.sequential (seqAccumulate (Dispatcher.ofTable [] 0) (.integer 3)) = .ok (Term.integer 9) := by
  simp only [Lynx.sequential_ofSequential]
  rw [seqAccumulate.eq_def]
  simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>/2», Erlang.erlang.«get/1»,
    Erlang.erlang.«put/2», Erlang.erlang.«+/2», Sequential.guard]
  rw [seqAccumulate.eq_def]
  simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>/2», Erlang.erlang.«get/1»,
    Erlang.erlang.«put/2», Erlang.erlang.«+/2», Sequential.guard]
  rw [seqAccumulate.eq_def]
  simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>/2», Erlang.erlang.«get/1»,
    Erlang.erlang.«put/2», Erlang.erlang.«+/2», Sequential.guard]
  rw [seqAccumulate.eq_def]
  simp [Erlang.erlang.«is_integer/1», Erlang.erlang.«>/2», Erlang.erlang.«get/1», Sequential.guard]
  rfl

private def seqLoopDiverge (d : Dispatcher) (x : Term) : Sequential Term := do
  let _ ← Erlang.erlang.«put/2» d (.atom "loop") x
  seqLoopDiverge d x
partial_fixpoint

theorem seqLoopDiverge_exhausted (d : Dispatcher) (x : Term) (env : Environment) :
    seqLoopDiverge d x env = .exhausted := by
  have post : ∀ env' v outEnv, seqLoopDiverge d x env' = .ok v outEnv → False := by
    apply seqLoopDiverge.fixpoint_induct d x
      (motive := fun f => ∀ env' v outEnv, f env' = .ok v outEnv → False)
    · exact Sequential.admissible_success (fun _ _ _ => False)
    · intro f ih env' v outEnv h
      exact ih _ v outEnv h
  cases h : seqLoopDiverge d x env with
  | exhausted => rfl
  | ok v outEnv => exact absurd h (post env v outEnv)
  | error e outEnv =>
    exfalso
    have postErr : ∀ env' e outEnv, seqLoopDiverge d x env' = .error e outEnv → False := by
      apply seqLoopDiverge.fixpoint_induct d x
        (motive := fun f => ∀ env' e outEnv, f env' = .error e outEnv → False)
      · exact Sequential.admissible_of_bottom
          (fun _ out => ∀ e outEnv, out = .error e outEnv → False) fun _ => by simp
      · intro f ih env' e outEnv h'
        exact ih _ e outEnv h'
    exact postErr env e outEnv h

end LynxTest.Term.Order

run_cmd LynxTest.ProofAudit.checkModule `LynxTest.Term.Order
run_cmd LynxTest.ProofAudit.checkModule `Lynx.Term.Order
