module

meta import LynxTest.ProofAudit
import Lynx
import Lynx.Modules.Erlang.erlang

namespace LynxTest.Term.Sequential
open Lynx Erlang.erlang

private def noFunctions : Dispatcher := Dispatcher.ofTable [] 0

/-- `Sequential.tryWith` passes the modified environment from a failing protected
computation to its exception handler. -/
theorem tryWith_catches_with_modified_env {α β : Type}
    (computation : Sequential α) (next : α → Sequential β)
    (handler : Exception → Sequential β) (env env' : Environment)
    (exception : Exception) (raised : exception ≠ .exhausted)
    (failed : computation env = .error exception env') :
    Sequential.tryWith computation next handler env = handler exception env' := by
  dsimp only [Sequential.tryWith]
  rw [failed]
  cases exception <;> first | rfl | contradiction

/-- `Sequential.handle` passes the modified environment from a failing protected
computation to its exception handler. -/
theorem handle_catches_with_modified_env {α : Type}
    (computation : Sequential α) (handler : Exception → Sequential α)
    (env env' : Environment) (exception : Exception) (raised : exception ≠ .exhausted)
    (failed : computation env = .error exception env') :
    Sequential.handle computation handler env = handler exception env' := by
  dsimp only [Sequential.handle]
  rw [failed]
  cases exception <;> first | rfl | contradiction

/-- Process-dictionary mutations performed before raising remain visible in the
`Sequential.tryWith` handler and in the final environment. -/
theorem tryWith_preserves_put_on_exception :
    Sequential.tryWith
      (do
        let _ ← «put/2» noFunctions (.atom "key") (.atom "protected")
        Sequential.error (.throw (.atom "failure")))
      Sequential.ok
      (fun exception => do
        let value ← «get/1» noFunctions (.atom "key")
        pure (Term.tuple #[exception.classTerm, exception.reason, value]))
      {} =
      .ok (Term.tuple #[.atom "throw", .atom "failure", .atom "protected"])
        { pdict := [(.atom "key", .atom "protected")] } := by
  rfl

/-- Process-dictionary mutations performed before raising remain visible in the
`Sequential.handle` handler and in the final environment. -/
theorem handle_preserves_put_on_exception :
    Sequential.handle
      (do
        let _ ← «put/2» noFunctions (.atom "key") (.atom "protected")
        Sequential.error (.exit (.atom "failure")))
      (fun exception => do
        let value ← «get/1» noFunctions (.atom "key")
        pure (Term.tuple #[exception.classTerm, exception.reason, value]))
      {} =
      .ok (Term.tuple #[.atom "exit", .atom "failure", .atom "protected"])
        { pdict := [(.atom "key", .atom "protected")] } := by
  rfl

/-- `Sequential.tryWith` discards modified environments and skips the handler when
the protected computation fails with `.error .exhausted env'`. -/
theorem tryWith_error_exhausted_discards_env {α β : Type}
    (computation : Sequential α) (next : α → Sequential β)
    (handler : Exception → Sequential β) (env env' : Environment)
    (exhausted : computation env = .error .exhausted env') :
    Sequential.tryWith computation next handler env = .exhausted := by
  dsimp only [Sequential.tryWith]
  rw [exhausted]

/-- `Sequential.handle` discards modified environments and skips the handler when
the protected computation fails with `.error .exhausted env'`. -/
theorem handle_error_exhausted_discards_env {α : Type}
    (computation : Sequential α) (handler : Exception → Sequential α)
    (env env' : Environment)
    (exhausted : computation env = .error .exhausted env') :
    Sequential.handle computation handler env = .exhausted := by
  dsimp only [Sequential.handle]
  rw [exhausted]

/-- `Sequential.tryWith` propagates `.exhausted` without calling the handler, even
after mutating the environment. -/
theorem tryWith_exhausted_after_put_skips_handler :
    Sequential.tryWith
      (do
        let _ ← «put/2» noFunctions (.atom "key") (.atom "mutated")
        (Sequential.exhausted : Sequential Term))
      Sequential.ok
      (fun _ => Sequential.ok (.atom "caught"))
      {} = .exhausted := by
  rfl

/-- `Sequential.handle` propagates `.exhausted` without calling the handler, even
after mutating the environment. -/
theorem handle_exhausted_after_put_skips_handler :
    Sequential.handle
      (do
        let _ ← «put/2» noFunctions (.atom "key") (.atom "mutated")
        (Sequential.exhausted : Sequential Term))
      (fun _ => Sequential.ok (.atom "caught"))
      {} = .exhausted := by
  rfl

/-- `Result.ofSequential` elides `.set` whenever the returned environment is
identical to the input environment. -/
theorem ofSequential_elides_set_of_identical {α : Type}
    (f : Environment → α) (g : Environment → Environment)
    (same : ∀ env, Environment.identical (g env) env = true) :
    Result.ofSequential (fun env => .ok (f env) (g env)) = .get fun env => .ok (f env) := by
  simp [Result.ofSequential, same]

/-- Pointwise elision: at an environment `env` where `computation env = .ok v env'`
and `Environment.identical env' env = true`, `Result.ofSequential` directly yields `.ok v`
without emitting `.set`. -/
theorem ofSequential_elides_set_at {α : Type}
    {computation : Sequential α} {env env' : Environment} {v : α}
    (hcomp : computation env = .ok v env')
    (hsame : Environment.identical env' env = true) :
    (match Result.ofSequential computation with
      | .get k => k env
      | r => r) = .ok v := by
  simp [Result.ofSequential, hcomp, hsame]

/-- Every read-only `Sequential` computation lifts via `Result.ofSequential` to a
read-only `Result` (never emitting `.set`). -/
theorem ofSequential_isReadOnly {α : Type} {computation : Sequential α}
    (readOnly : Sequential.IsReadOnly computation) :
    Result.IsReadOnly (Result.ofSequential computation) := by
  intro env
  have h := readOnly env
  dsimp only [Result.ofSequential]
  cases hcomp : computation env with
  | ok value env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    subst heq
    simp [Environment.identical_refl]
  | error exception env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    subst heq
    simp [Environment.identical_refl]
  | exhausted =>
    simp

/-- A read-only `Sequential` computation returning `.ok` lifts to `.get fun env => .ok ...`
with no `.set`. -/
theorem ofSequential_elides_set_of_readOnly_ok {α : Type}
    {computation : Sequential α} (readOnly : Sequential.IsReadOnly computation)
    (okVal : Environment → α)
    (returnsOk : ∀ env, (computation env).toOutcome = .ok (okVal env)) :
    Result.ofSequential computation = .get fun env => .ok (okVal env) := by
  dsimp only [Result.ofSequential]
  congr 1
  funext env
  have hro := readOnly env
  have hok := returnsOk env
  cases hcomp : computation env with
  | ok value env' =>
    rw [hcomp] at hro hok
    have heq : env' = env := hro
    have hval : value = okVal env := by simpa using hok
    subst heq hval
    simp [Environment.identical_refl]
  | error exception env' =>
    rw [hcomp] at hok
    simp at hok
  | exhausted =>
    rw [hcomp] at hok
    simp at hok

/-- Concrete read-only check: `erlang:self/0` elides `.set`. -/
theorem ofSequential_self_elides_set :
    Result.ofSequential («self/0» noFunctions) = .get fun env => .ok (.pid env.currentPid) := by
  simp [«self/0», Result.ofSequential, Environment.identical_refl]

/-- Concrete read-only check: `erlang:get/1` elides `.set`. -/
theorem ofSequential_get_elides_set (key : Term) :
    Result.ofSequential («get/1» noFunctions key) =
      .get fun env => .ok ((env.pdict.findSome? fun (stored, value) =>
        if Term.equalExact (Term.fuel key stored) key stored then some value else none).getD
          (.atom "undefined")) := by
  simp [«get/1», Sequential.ok, Result.ofSequential, Environment.identical_refl]

/-- `Result.ofSequential` emits `.set env' (.ok v)` whenever `Environment.identical env' env = false`. -/
theorem ofSequential_emits_set_of_not_identical {α : Type}
    (f : Environment → α) (g : Environment → Environment)
    (diff : ∀ env, Environment.identical (g env) env = false) :
    Result.ofSequential (fun env => .ok (f env) (g env)) =
      .get fun env => .set (g env) (.ok (f env)) := by
  simp [Result.ofSequential, diff]

/-- Pointwise emission: at an environment `env` where `computation env = .ok v env'`
and `Environment.identical env' env = false`, `Result.ofSequential` emits `.set env' (.ok v)`. -/
theorem ofSequential_emits_set_at {α : Type}
    {computation : Sequential α} {env env' : Environment} {v : α}
    (hcomp : computation env = .ok v env')
    (hdiff : Environment.identical env' env = false) :
    (match Result.ofSequential computation with
      | .get k => k env
      | r => r) = .set env' (.ok v) := by
  simp [Result.ofSequential, hcomp, hdiff]

/-- Concrete mutating check: `erlang:make_ref/0` always emits `.set` with the
incremented `refCounter`. -/
theorem ofSequential_make_ref_emits_set :
    Result.ofSequential («make_ref/0» noFunctions) =
      .get fun env =>
        .set { env with refCounter := env.refCounter + 1 }
          (.ok (.reference (env.currentPid ++ [env.refCounter + 1]))) := by
  refine ofSequential_emits_set_of_not_identical _ _ fun env => ?_
  have hne : (env.refCounter + 1 == env.refCounter) = false := by simp
  simp [Environment.identical, hne]

/-- Concrete mutating check: `erlang:put/2` at `{}` emits `.set` with the updated
process dictionary. -/
theorem ofSequential_put_at_empty_emits_set :
    (match Result.ofSequential («put/2» noFunctions (.atom "k") (.atom "v")) with
      | .get k => k {}
      | r => r) =
      .set { pdict := [(.atom "k", .atom "v")] } (.ok (.atom "undefined")) := by
  cbv

end LynxTest.Term.Sequential

run_cmd do
  LynxTest.ProofAudit.checkModule `Lynx.Term.Sequential
  LynxTest.ProofAudit.checkModule `LynxTest.Term.Sequential
