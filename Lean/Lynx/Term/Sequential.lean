module

public import Lynx.Term.DataTypes
public import Lynx.Term.Compare
public import Lynx.Term.Except

/-! Single-process computations that read and update only their own `Environment`,
with no concurrent process requests. `Sequential α := Environment → SeqOut α`
supports `MonoBind` and `partial_fixpoint` directly, and embeds into `Result`
via `Result.ofSequential`. -/

public section

namespace Lynx

namespace Environment

/-- Whether two environments are identical field by field. -/
@[expose] def identical (first second : Environment) : Bool :=
  first.currentPid == second.currentPid &&
    first.refCounter == second.refCounter &&
    Term.identicalEntries first.pdict second.pdict &&
    match first.recorded, second.recorded with
    | some left, some right => Term.identical left right
    | none, none => true
    | _, _ => false

theorem identical_refl (env : Environment) : identical env env = true := by
  cases env with
  | mk pid count pdict recorded =>
    cases recorded with
    | none => simp [identical, Term.identicalEntries_refl]
    | some value => simp [identical, Term.identicalEntries_refl, Term.identical_refl]

theorem eq_of_identical {first second : Environment} (same : identical first second = true) :
    first = second := by
  cases first with
  | mk pid count pdict recorded =>
    cases second with
    | mk pid' count' pdict' recorded' =>
      simp only [identical, Bool.and_eq_true, beq_iff_eq] at same
      obtain ⟨⟨⟨rfl, rfl⟩, pdictEq⟩, recEq⟩ := same
      have hpdict := Term.eq_of_identicalEntries pdictEq
      subst hpdict
      cases recorded <;> cases recorded'
      · rfl
      · simp at recEq
      · simp at recEq
      · simp only [Term.eq_of_identical recEq]

end Environment

namespace SeqOut

/-- Project a sequential outcome to a process `Outcome`, discarding the final
environment. -/
@[expose] def toOutcome : SeqOut α → Outcome α
  | .ok value _ => .ok value
  | .error exception _ => .error exception
  | .exhausted => .error .exhausted

@[simp] theorem toOutcome_ok (value : α) (env : Environment) :
    (SeqOut.ok value env).toOutcome = .ok value := rfl

@[simp] theorem toOutcome_error {α : Type} (exception : Exception) (env : Environment) :
    (SeqOut.error exception env : SeqOut α).toOutcome = .error exception := rfl

@[simp] theorem toOutcome_exhausted :
    (SeqOut.exhausted : SeqOut α).toOutcome = .error .exhausted := rfl

theorem toOutcome_eq_ok (out : SeqOut α) (value : α) :
    out.toOutcome = .ok value ↔ ∃ env, out = .ok value env := by
  cases out <;> simp [toOutcome]

end SeqOut

namespace Sequential

@[expose] protected def ok (value : α) : Sequential α := fun env => .ok value env

@[expose] protected def error (exception : Exception) : Sequential α := fun env =>
  match exception with
  | .exhausted => .exhausted
  | _ => .error exception env

@[expose] protected def exhausted : Sequential α := fun _ => .exhausted

@[expose] protected def get : Sequential Environment := fun env => .ok env env

@[expose] protected def set (env : Environment) : Sequential Unit := fun _ => .ok () env

@[expose] protected def bind (computation : Sequential α) (next : α → Sequential β) :
    Sequential β := fun env =>
  match computation env with
  | .ok value env' => next value env'
  | .error exception env' => .error exception env'
  | .exhausted => .exhausted

instance : Monad @Sequential where
  pure := Sequential.ok
  bind := Sequential.bind

private theorem bind_assoc_proof (computation : Sequential α)
    (next : α → Sequential β) (final : β → Sequential γ) :
    Sequential.bind (Sequential.bind computation next) final =
      Sequential.bind computation fun value => Sequential.bind (next value) final := by
  funext env
  dsimp only [Sequential.bind]
  cases computation env with
  | ok value env' => rfl
  | error exception env' => rfl
  | exhausted => rfl

private theorem id_map_proof (computation : Sequential α) :
    (computation >>= Sequential.ok) = computation := by
  funext env
  dsimp only [Bind.bind, Sequential.bind, Sequential.ok]
  cases computation env <;> rfl

instance : LawfulMonad @Sequential := LawfulMonad.mk' _
  (id_map := id_map_proof)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := bind_assoc_proof)

instance : MonadStateOf Environment @Sequential where
  get := Sequential.get
  set := Sequential.set
  modifyGet update := fun env =>
    let (value, next) := update env
    .ok value next

/-- Handle exceptions raised by a sequential computation. `exhausted` is not an
Erlang exception, so it propagates without reaching the handler. -/
@[expose] protected def handle (computation : Sequential α)
    (handler : Exception → Sequential α) : Sequential α := fun env =>
  match computation env with
  | .ok value env' => .ok value env'
  | .error .exhausted _ => .exhausted
  | .error exception env' => handler exception env'
  | .exhausted => .exhausted

instance : MonadExceptOf Exception @Sequential where
  throw := Sequential.error
  tryCatch := Sequential.handle

/-- Embed a pure computation into `Sequential`. `Exception.exhausted` maps to
`SeqOut.exhausted` so partial fixed points and cutoffs share one bottom. -/
@[expose] def ofExcept (reply : Except Exception α) : Sequential α := fun env =>
  match reply with
  | .ok value => .ok value env
  | .error .exhausted => .exhausted
  | .error exception => .error exception env

instance : MonadLift (Except Exception) @Sequential := ⟨ofExcept⟩

@[simp] theorem pure_eq_ok (value : α) : (pure value : Sequential α) = Sequential.ok value := rfl

@[simp] theorem throw_eq_error (exception : Exception) :
    (throw exception : Sequential α) = Sequential.error exception := rfl

@[simp] theorem error_exhausted :
    (Sequential.error .exhausted : Sequential α) = Sequential.exhausted := rfl

@[simp] theorem ofExcept_ok (value : α) :
    ofExcept (.ok value) = Sequential.ok value := rfl

@[simp] theorem ofExcept_error {α : Type} (exception : Exception) :
    (ofExcept (.error exception) : Sequential α) = Sequential.error exception := by
  cases exception <;> rfl

@[simp] theorem ok_bind (value : α) (next : α → Sequential β) :
    (Sequential.ok value >>= next) = next value := rfl

@[simp] theorem ok_apply (value : α) (env : Environment) :
    Sequential.ok value env = .ok value env := rfl

@[simp] theorem ok_env_bind (value : α) (env' : Environment → Environment)
    (next : α → Sequential β) :
    ((fun env => .ok value (env' env)) >>= next) = fun env => next value (env' env) := rfl

@[simp] theorem error_bind (exception : Exception) (next : α → Sequential β) :
    (Sequential.error exception >>= next) = Sequential.error exception := by
  cases exception <;> rfl

@[simp] theorem exhausted_bind (next : α → Sequential β) :
    (Sequential.exhausted >>= next) = (Sequential.exhausted : Sequential β) := rfl

@[simp] theorem get_bind (next : Environment → Sequential β) :
    (Sequential.get >>= next) = fun env => next env env := rfl

@[simp] theorem set_bind (env : Environment) (next : Unit → Sequential β) :
    (Sequential.set env >>= next) = fun _ => next () env := rfl

@[simp] theorem monadState_get_eq : (get : Sequential Environment) = Sequential.get := rfl

@[simp] theorem monadState_set_eq (env : Environment) :
    (set env : Sequential Unit) = Sequential.set env := rfl

theorem bind_eq_ok (computation : Sequential α) (next : α → Sequential β)
    (env final : Environment) (value : β) :
    (computation >>= next) env = .ok value final ↔
      ∃ input mid, computation env = .ok input mid ∧ next input mid = .ok value final := by
  dsimp only [Bind.bind, Sequential.bind]
  cases computation env with
  | ok input mid =>
    constructor
    · intro h; exact ⟨input, mid, rfl, h⟩
    · rintro ⟨_, _, h1, h2⟩; cases h1; exact h2
  | error exception mid => simp
  | exhausted => simp

/-- Catch only the protected computation. Exceptions raised by either
continuation propagate to an enclosing handler. `exhausted` propagates
without reaching the handler. -/
@[expose] def tryWith (computation : Sequential α) (next : α → Sequential β)
    (handler : Exception → Sequential β) : Sequential β := fun env =>
  match computation env with
  | .ok value env' => next value env'
  | .error .exhausted _ => .exhausted
  | .error exception env' => handler exception env'
  | .exhausted => .exhausted

@[simp] theorem tryWith_ok (value : α) (next : α → Sequential β)
    (handler : Exception → Sequential β) :
    tryWith (Sequential.ok value) next handler = next value := rfl

@[simp] theorem tryWith_ok_env (value : α) (env' : Environment → Environment)
    (next : α → Sequential β) (handler : Exception → Sequential β) :
    tryWith (fun env => .ok value (env' env)) next handler =
      fun env => next value (env' env) := rfl

@[simp] theorem tryWith_error (exception : Exception) (next : α → Sequential β)
    (handler : Exception → Sequential β) (raised : exception ≠ .exhausted) :
    tryWith (Sequential.error exception) next handler = handler exception := by
  cases exception <;> first | rfl | contradiction

@[simp] theorem tryWith_exhausted (next : α → Sequential β)
    (handler : Exception → Sequential β) :
    tryWith Sequential.exhausted next handler = Sequential.exhausted := rfl

/-- Erlang `orelse`, or Elixir's strict `or` when `badbool`. -/
@[expose, macro_inline] def orElse (left right : Sequential Term)
    (badbool : Bool := false) : Sequential Term :=
  Sequential.bind left fun value => match value with
    | .atom "true" => Sequential.ok (.atom "true")
    | .atom "false" => right
    | other => Sequential.error (.error (if badbool then .tuple #[.atom "badbool", .atom "or", other]
        else .tuple #[.atom "badarg", other]))

/-- Erlang `andalso`, or Elixir's strict `and` when `badbool`. -/
@[expose, macro_inline] def andAlso (left right : Sequential Term)
    (badbool : Bool := false) : Sequential Term :=
  Sequential.bind left fun value => match value with
    | .atom "true" => right
    | .atom "false" => Sequential.ok (.atom "false")
    | other => Sequential.error (.error (if badbool then .tuple #[.atom "badbool", .atom "and", other]
        else .tuple #[.atom "badarg", other]))

theorem orElse_eq (left right : Sequential Term) (badbool : Bool) :
    orElse left right badbool = left >>= fun value => match value with
      | .atom "true" => Sequential.ok (.atom "true")
      | .atom "false" => right
      | other => Sequential.error (.error (if badbool then .tuple #[.atom "badbool", .atom "or", other]
          else .tuple #[.atom "badarg", other])) := rfl

theorem andAlso_eq (left right : Sequential Term) (badbool : Bool) :
    andAlso left right badbool = left >>= fun value => match value with
      | .atom "true" => right
      | .atom "false" => Sequential.ok (.atom "false")
      | other => Sequential.error (.error (if badbool then .tuple #[.atom "badbool", .atom "and", other]
          else .tuple #[.atom "badarg", other])) := rfl

@[simp] theorem orElse_error (exception : Exception) (right : Sequential Term) (badbool : Bool) :
    orElse (Sequential.error exception) right badbool = Sequential.error exception := by
  cases exception <;> rfl

@[simp] theorem orElse_exhausted (right : Sequential Term) (badbool : Bool) :
    orElse Sequential.exhausted right badbool = Sequential.exhausted := rfl

@[simp] theorem orElse_true (right : Sequential Term) (badbool : Bool) :
    orElse (Sequential.ok (.atom "true")) right badbool = Sequential.ok (.atom "true") := rfl

@[simp] theorem orElse_false (right : Sequential Term) (badbool : Bool) :
    orElse (Sequential.ok (.atom "false")) right badbool = right := rfl

@[simp] theorem andAlso_error (exception : Exception) (right : Sequential Term) (badbool : Bool) :
    andAlso (Sequential.error exception) right badbool = Sequential.error exception := by
  cases exception <;> rfl

@[simp] theorem andAlso_exhausted (right : Sequential Term) (badbool : Bool) :
    andAlso Sequential.exhausted right badbool = Sequential.exhausted := rfl

@[simp] theorem andAlso_true (right : Sequential Term) (badbool : Bool) :
    andAlso (Sequential.ok (.atom "true")) right badbool = right := rfl

@[simp] theorem andAlso_false (right : Sequential Term) (badbool : Bool) :
    andAlso (Sequential.ok (.atom "false")) right badbool = Sequential.ok (.atom "false") := rfl

@[simp] theorem orElse_ofExcept (left right : Except Exception Term) (badbool : Bool) :
    orElse (ofExcept left) (ofExcept right) badbool =
      ofExcept (Except.orElse left right badbool) := by
  cases left with
  | error e => cases e <;> rfl
  | ok v =>
    cases v <;> try (cases right with | error e => cases e <;> rfl | ok _ => rfl)
    rename_i s
    by_cases ht : s = "true"
    · subst ht; rfl
    · by_cases hf : s = "false"
      · subst hf; cases right with | error e => cases e <;> rfl | ok _ => rfl
      · funext env
        simp [orElse, Except.orElse, Sequential.bind, ofExcept, Sequential.error, ht, hf]

@[simp] theorem andAlso_ofExcept (left right : Except Exception Term) (badbool : Bool) :
    andAlso (ofExcept left) (ofExcept right) badbool =
      ofExcept (Except.andAlso left right badbool) := by
  cases left with
  | error e => cases e <;> rfl
  | ok v =>
    cases v <;> try (cases right with | error e => cases e <;> rfl | ok _ => rfl)
    rename_i s
    by_cases ht : s = "true"
    · subst ht; cases right with | error e => cases e <;> rfl | ok _ => rfl
    · by_cases hf : s = "false"
      · subst hf; rfl
      · funext env
        simp [andAlso, Except.andAlso, Sequential.bind, ofExcept, Sequential.error, ht, hf]

/-- Erlang guards select their body only on the atom `true`. -/
@[expose] def guardPassed (computation : Sequential Term) (env : Environment) : Bool :=
  match computation env with
  | .ok (.atom value) _ => value == "true"
  | _ => false

/-- Whether a sequential computation did not return at `env`. -/
@[expose] def isExhausted (computation : Sequential α) (env : Environment) : Bool :=
  match computation env with
  | .exhausted => true
  | .error .exhausted _ => true
  | _ => false

/-- Run a Core guard, falling through on exceptions and values other than `true`. -/
@[expose] def guard (computation : Sequential Term)
    (body next : Unit → Sequential α) : Sequential α :=
  tryWith computation
    (fun value => match value with | .atom "true" => body () | _ => next ())
    (fun _ => next ())

@[simp] theorem guard_eq (computation : Sequential Term)
    (body next : Unit → Sequential α) :
    guard computation body next = tryWith computation
      (fun value => match value with | .atom "true" => body () | _ => next ())
      (fun _ => next ()) := rfl

@[simp] theorem guard_ok (value : Term) (body next : Unit → Sequential α) :
    guard (Sequential.ok value) body next =
      match value with | .atom "true" => body () | _ => next () := rfl

@[simp] theorem guard_exhausted (body next : Unit → Sequential α) :
    guard Sequential.exhausted body next = Sequential.exhausted := rfl

/-- Whether a `SeqOut` preserves `env`. -/
@[expose] def preservesEnv (env : Environment) : SeqOut α → Prop
  | .ok _ env' => env' = env
  | .error _ env' => env' = env
  | .exhausted => True

/-- A guard may read its process environment, but cannot modify it. -/
@[expose] def IsReadOnly (computation : Sequential α) : Prop :=
  ∀ env, preservesEnv env (computation env)

@[simp] theorem isReadOnly_ok (value : α) : IsReadOnly (Sequential.ok value) := fun _ => rfl

@[simp] theorem isReadOnly_error (exception : Exception) :
    IsReadOnly (Sequential.error exception : Sequential α) := fun _ => by
  cases exception <;> simp [Sequential.error, preservesEnv]

@[simp] theorem isReadOnly_exhausted : IsReadOnly (Sequential.exhausted : Sequential α) :=
  fun _ => trivial

@[simp] theorem isReadOnly_get : IsReadOnly Sequential.get := fun _ => rfl

@[simp↓] theorem isReadOnly_ofExcept (reply : Except Exception α) :
    IsReadOnly (ofExcept reply) := fun _ => by
  cases reply with
  | ok _ => rfl
  | error e => cases e <;> simp [ofExcept, preservesEnv]

@[simp↓] theorem IsReadOnly.bind (computation : Sequential α) (next : α → Sequential β)
    (readOnly : IsReadOnly computation) (nextReadOnly : ∀ value, IsReadOnly (next value)) :
    IsReadOnly (Sequential.bind computation next) := by
  intro env
  have h := readOnly env
  change preservesEnv env (Sequential.bind computation next env)
  dsimp only [Sequential.bind]
  cases hcomp : computation env with
  | ok value env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    rw [heq]
    exact nextReadOnly value env
  | error exception env' =>
    rw [hcomp] at h
    exact h
  | exhausted => trivial

@[simp↓] theorem IsReadOnly.bind_monadic (computation : Sequential α) (next : α → Sequential β)
    (readOnly : IsReadOnly computation) (nextReadOnly : ∀ value, IsReadOnly (next value)) :
    IsReadOnly (computation >>= next) :=
  IsReadOnly.bind computation next readOnly nextReadOnly

@[simp↓] theorem IsReadOnly.handle (computation : Sequential α)
    (handler : Exception → Sequential α) (readOnly : IsReadOnly computation)
    (handlerReadOnly : ∀ exception, IsReadOnly (handler exception)) :
    IsReadOnly (Sequential.handle computation handler) := by
  intro env
  have h := readOnly env
  change preservesEnv env (Sequential.handle computation handler env)
  dsimp only [Sequential.handle]
  cases hcomp : computation env with
  | ok value env' => rw [hcomp] at h; exact h
  | error exception env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    rw [heq]
    cases exception
    case exhausted => trivial
    all_goals exact handlerReadOnly _ env
  | exhausted => trivial

@[simp↓] theorem IsReadOnly.tryWith (computation : Sequential α) (next : α → Sequential β)
    (handler : Exception → Sequential β) (readOnly : IsReadOnly computation)
    (nextReadOnly : ∀ value, IsReadOnly (next value))
    (handlerReadOnly : ∀ exception, IsReadOnly (handler exception)) :
    IsReadOnly (Sequential.tryWith computation next handler) := by
  intro env
  have h := readOnly env
  change preservesEnv env (Sequential.tryWith computation next handler env)
  dsimp only [Sequential.tryWith]
  cases hcomp : computation env with
  | ok value env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    rw [heq]
    exact nextReadOnly value env
  | error exception env' =>
    rw [hcomp] at h
    have heq : env' = env := h
    rw [heq]
    cases exception
    case exhausted => trivial
    all_goals exact handlerReadOnly _ env
  | exhausted => trivial

@[simp↓] theorem IsReadOnly.guard (computation : Sequential Term)
    (body next : Unit → Sequential α) (readOnly : IsReadOnly computation)
    (bodyReadOnly : ∀ token, IsReadOnly (body token))
    (nextReadOnly : ∀ token, IsReadOnly (next token)) :
    IsReadOnly (Sequential.guard computation body next) := by
  unfold Sequential.guard
  apply IsReadOnly.tryWith _ _ _ readOnly
  · intro value
    split <;> simp_all
  · exact fun _ => nextReadOnly ()

@[simp↓] theorem IsReadOnly.orElse (left right : Sequential Term) (badbool : Bool)
    (leftReadOnly : IsReadOnly left) (rightReadOnly : IsReadOnly right) :
    IsReadOnly (orElse left right badbool) := by
  apply IsReadOnly.bind _ _ leftReadOnly
  intro value
  split <;> simp_all

@[simp↓] theorem IsReadOnly.andAlso (left right : Sequential Term) (badbool : Bool)
    (leftReadOnly : IsReadOnly left) (rightReadOnly : IsReadOnly right) :
    IsReadOnly (andAlso left right badbool) := by
  apply IsReadOnly.bind _ _ leftReadOnly
  intro value
  split <;> simp_all

/-- Evaluate a proven read-only sequential computation without modifying the environment. -/
@[expose] def toExceptRead (computation : Sequential α) (env : Environment)
    (_readOnly : IsReadOnly computation) : Except Exception α :=
  match computation env with
  | .ok value _ => .ok value
  | .error exception _ => .error exception
  | .exhausted => .error .exhausted

@[simp] theorem toExceptRead_ofExcept (reply : Except Exception α) (env : Environment)
    (readOnly : IsReadOnly (ofExcept reply)) :
    toExceptRead (ofExcept reply) env readOnly = reply := by
  cases reply with
  | ok _ => rfl
  | error e => cases e <;> rfl

/-- A bind of an embedded pure call whose continuation also receives the call's
equation, stated about the pure call itself. -/
@[expose] def ofExceptWith (reply : Except Exception α)
    (next : (value : α) → reply = .ok value → Sequential β) : Sequential β :=
  match (generalizing := false) returned : reply with
  | .ok value => next value returned
  | .error .exhausted => Sequential.exhausted
  | .error exception => Sequential.error exception

@[wf_preprocess ↓] theorem ofExcept_bind_wf (reply : Except Exception α)
    (next : α → Sequential β) :
    ofExcept reply >>= next =
      ofExceptWith reply (fun value _ => binderNameHint value next (next (wfParam value))) := by
  cases reply with
  | ok _ => rfl
  | error e => cases e <;> rfl

@[wf_preprocess ↓] theorem ofExcept_bind_explicit_wf (reply : Except Exception α)
    (next : α → Sequential β) :
    Sequential.bind (ofExcept reply) next =
      ofExceptWith reply (fun value _ => binderNameHint value next (next (wfParam value))) := by
  cases reply with
  | ok _ => rfl
  | error e => cases e <;> rfl

@[wf_preprocess ↓] theorem guard_ofExcept_wf (reply : Except Exception Term)
    (body next : Unit → Sequential α) :
    guard (ofExcept reply) body next =
      if Except.isExhausted reply then Sequential.exhausted
      else if Except.guardPassed reply then body () else next () := by
  cases reply with
  | error e => cases e <;> rfl
  | ok value =>
    cases value <;> simp [Except.guardPassed, Except.isExhausted]
    rename_i s
    by_cases h : s = "true" <;> simp_all

private theorem guard_wf_aux {α : Type} (out : SeqOut Term) (env : Environment)
    (h : preservesEnv env out) (body next : Unit → Sequential α) :
    Sequential.guard (fun _ => out) body next env =
      if isExhausted (fun _ => out) env then .exhausted
      else if guardPassed (fun _ => out) env then body () env else next () env := by
  cases out with
  | exhausted => rfl
  | error e env' =>
    have heq : env' = env := h
    rw [heq]
    cases e <;> rfl
  | ok value env' =>
    have heq : env' = env := h
    rw [heq]
    cases value <;> try rfl
    rename_i s
    by_cases accepted : s = "true" <;> simp [Sequential.guard, tryWith, isExhausted, guardPassed, accepted]

@[wf_preprocess] theorem guard_wf (computation : Sequential Term) (readOnly : IsReadOnly computation)
    (body next : Unit → Sequential α) :
    Sequential.guard computation body next = fun env =>
      if isExhausted computation env then .exhausted
      else if guardPassed computation env then body () env else next () env := by
  funext env
  exact guard_wf_aux (computation env) env (readOnly env) body next

end Sequential

namespace Result

/-- Embed a sequential computation in a resumable computation using at most one
`.get` and one `.set` (depth ≤ 2). Read-only outcomes skip `.set` so concurrent
step counts are preserved. -/
@[expose] def ofSequential (computation : Sequential α) : Result α :=
  .get fun env =>
    match computation env with
    | .ok value env' =>
      if Environment.identical env' env then .ok value else .set env' (.ok value)
    | .error exception env' =>
      if Environment.identical env' env then .error exception else .set env' (.error exception)
    | .exhausted => .error .exhausted

instance : MonadLift @Sequential @Result := ⟨Result.ofSequential⟩

instance : CoeOut (Sequential α) (Result α) := ⟨Result.ofSequential⟩

@[simp] theorem ofSequential_readOnly (f : Environment → α) :
    ofSequential (fun env => .ok (f env) env) = .get fun env => .ok (f env) := by
  simp [ofSequential, Environment.identical_refl]

@[simp] theorem ofSequential_ok (value : α) :
    ofSequential (Sequential.ok value) = .get fun _ => .ok value := by
  simp [ofSequential, Sequential.ok, Environment.identical_refl]

@[simp] theorem ofSequential_exhausted :
    ofSequential (Sequential.exhausted : Sequential α) = .get fun _ => .error .exhausted := rfl

@[simp] theorem ofSequential_error (exception : Exception) (raised : exception ≠ .exhausted) :
    ofSequential (Sequential.error exception : Sequential α) = .get fun _ => .error exception := by
  cases exception with
  | exhausted => contradiction
  | error _ | throw _ | exit _ =>
    simp [ofSequential, Sequential.error, Environment.identical_refl]

theorem ofSequential_ofExcept (reply : Except Exception α) :
    ofSequential (Sequential.ofExcept reply) = .get fun _ => Result.ofExcept reply := by
  cases reply with
  | ok _ => simp
  | error e => cases e <;> simp [Result.ofExcept]

end Result

end Lynx
