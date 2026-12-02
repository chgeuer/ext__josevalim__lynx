module

public import Lynx.Term.DataTypes
public import Lynx.Term.Except
public import Lynx.Term.Sequential
public import Init.Internal.Order.Basic
import all Init.Internal.Order.Basic

public section

namespace Lynx.Order
open Lean.Order

/-- Public pointwise interface for the function order used by fixed points. -/
theorem rel_pi {ι : Sort u} {β : ι → Sort v} [∀ i, PartialOrder (β i)]
    (left right : ∀ i, β i) :
    PartialOrder.rel left right ↔ ∀ i, PartialOrder.rel (left i) (right i) := Iff.rfl

/-- Public componentwise interface for mutually recursive fixed points. -/
theorem rel_pprod {α : Sort u} {β : Sort v} [PartialOrder α] [PartialOrder β]
    (left right : α ×' β) : PartialOrder.rel left right ↔
      PartialOrder.rel left.1 right.1 ∧ PartialOrder.rel left.2 right.2 := Iff.rfl

end Lynx.Order

namespace Lynx.Result
open Lean.Order

/-- Partial computations approximate a result by not returning, or return it
exactly. An explicit bottom makes recursive calls under a bind usable in fixed points. -/
noncomputable instance resultCCPO : CCPO (Result α) :=
  inferInstanceAs (CCPO (FlatOrder (Result.error .exhausted : Result α)))

/-- Postconditions on successful returns hold vacuously at the bottom. -/
theorem admissible_success (post : α → Prop) :
    admissible (fun computation : Result α => ∀ value, computation = .ok value → post value) := by
  apply admissible_flatOrder
  change ∀ value, (Result.error .exhausted : Result α) = .ok value → post value
  simp

theorem bind_mono_left {left right : Result α} (next : α → Result β)
    (below : PartialOrder.rel left right) :
    PartialOrder.rel (left >>= next) (right >>= next) := by
  change FlatOrder.rel left right at below
  cases below with
  | bot => exact FlatOrder.rel.bot
  | refl => exact FlatOrder.rel.refl

theorem bind_mono_pure (computation : Result α) (pure : IsPure computation)
    {left right : α → Result β} (below : ∀ value, PartialOrder.rel (left value) (right value)) :
    PartialOrder.rel (computation >>= left) (computation >>= right) := by
  cases computation <;> simp [IsPure] at pure
  · exact below _
  · exact PartialOrder.rel_refl

theorem tryWith_mono_pure (computation : Result α) (pure : IsPure computation)
    {left right : α → Result β} {leftError rightError : Exception → Result β}
    (below : ∀ value, PartialOrder.rel (left value) (right value))
    (errors : ∀ exception, PartialOrder.rel (leftError exception) (rightError exception)) :
    PartialOrder.rel (tryWith computation left leftError) (tryWith computation right rightError) := by
  cases computation <;> simp [IsPure] at pure
  · simpa using below _
  · rename_i exception
    cases exception
    case exhausted => exact PartialOrder.rel_refl
    all_goals simpa using errors _

theorem bind_eq_ok (computation : Result α) (next : α → Result β) (value : β) :
    (computation >>= next) = .ok value ↔
      ∃ input, computation = .ok input ∧ next input = .ok value := by
  cases computation <;> simp

end Lynx.Result

namespace Lynx.Except
open Lean.Order

/-! Pure computations approximate a result by not returning, or return it
exactly. Handlers propagate `exhausted`, so every combinator is monotone and
`partial_fixpoint` proves monotonicity of translated bodies itself. -/

instance instPartialOrder : PartialOrder (Except Exception α) :=
  inferInstanceAs (PartialOrder (FlatOrder (.error .exhausted : Except Exception α)))

noncomputable instance instCCPO : CCPO (Except Exception α) :=
  inferInstanceAs (CCPO (FlatOrder (.error .exhausted : Except Exception α)))

instance : MonoBind (Except Exception) where
  bind_mono_left below := by
    change FlatOrder.rel _ _ at below
    cases below
    · exact FlatOrder.rel.bot
    · exact FlatOrder.rel.refl
  bind_mono_right := by
    intro _ _ computation _ _ below
    cases computation
    · exact FlatOrder.rel.refl
    · exact below _

/-- Fixed-point induction can establish any property that holds when the
computation does not return. -/
theorem admissible_of_bottom (property : Except Exception α → Prop)
    (bottom : property (.error .exhausted)) : admissible property :=
  admissible_flatOrder (b := (.error .exhausted : Except Exception α)) property bottom

/-- Postconditions on successful returns hold vacuously at the bottom. -/
theorem admissible_success (post : α → Prop) :
    admissible (fun computation : Except Exception α =>
      ∀ value, computation = .ok value → post value) :=
  admissible_of_bottom _ (by simp)

/-! Postconditions on every successful return of a function, for its fixed-point
induction principle. The motive of `f.fixpoint_induct` for a translated function
`f` of `n` arguments has the shape of `admissible_returnsN`:

    apply f.fixpoint_induct (motive := fun f => ∀ a₁ … aₙ v, f a₁ … aₙ = .ok v → post a₁ … aₙ v)
    · exact Lynx.Except.admissible_returnsN _
-/

theorem admissible_returns1 (post : α₁ → β → Prop) :
    admissible (fun f : α₁ → Except Exception β =>
      ∀ a₁ v, f a₁ = .ok v → post a₁ v) :=
  admissible_pi_apply (fun a₁ (g : Except Exception β) => ∀ v, g = .ok v → post a₁ v)
    fun a₁ => admissible_success (post a₁)

theorem admissible_returns2 (post : α₁ → α₂ → β → Prop) :
    admissible (fun f : α₁ → α₂ → Except Exception β =>
      ∀ a₁ a₂ v, f a₁ a₂ = .ok v → post a₁ a₂ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → Except Exception β) => ∀ a₂ v, g a₂ = .ok v → post a₁ a₂ v)
    fun a₁ => admissible_returns1 (post a₁)

theorem admissible_returns3 (post : α₁ → α₂ → α₃ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → Except Exception β =>
      ∀ a₁ a₂ a₃ v, f a₁ a₂ a₃ = .ok v → post a₁ a₂ a₃ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → Except Exception β) => ∀ a₂ a₃ v, g a₂ a₃ = .ok v → post a₁ a₂ a₃ v)
    fun a₁ => admissible_returns2 (post a₁)

theorem admissible_returns4 (post : α₁ → α₂ → α₃ → α₄ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ v, f a₁ a₂ a₃ a₄ = .ok v → post a₁ a₂ a₃ a₄ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → Except Exception β) =>
      ∀ a₂ a₃ a₄ v, g a₂ a₃ a₄ = .ok v → post a₁ a₂ a₃ a₄ v)
    fun a₁ => admissible_returns3 (post a₁)

theorem admissible_returns5 (post : α₁ → α₂ → α₃ → α₄ → α₅ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ v, f a₁ a₂ a₃ a₄ a₅ = .ok v → post a₁ a₂ a₃ a₄ a₅ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ v, g a₂ a₃ a₄ a₅ = .ok v → post a₁ a₂ a₃ a₄ a₅ v)
    fun a₁ => admissible_returns4 (post a₁)

theorem admissible_returns6 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ v, f a₁ a₂ a₃ a₄ a₅ a₆ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ v, g a₂ a₃ a₄ a₅ a₆ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ v)
    fun a₁ => admissible_returns5 (post a₁)

-- Deeper function types need a larger instance search for their order.
set_option synthInstance.maxSize 2048 in
theorem admissible_returns7 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ v, f a₁ a₂ a₃ a₄ a₅ a₆ a₇ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ v, g a₂ a₃ a₄ a₅ a₆ a₇ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ v)
    fun a₁ => admissible_returns6 (post a₁)

set_option synthInstance.maxSize 2048 in
theorem admissible_returns8 (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → β → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Except Exception β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v,
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v) :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Except Exception β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v, g a₂ a₃ a₄ a₅ a₆ a₇ a₈ = .ok v → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ v)
    fun a₁ => admissible_returns7 (post a₁)

/-- A computation below another either does not return or equals it. -/
private theorem rel_cases {left right : Except Exception α} (below : left ⊑ right) :
    left = .error .exhausted ∨ left = right := by
  change FlatOrder.rel _ _ at below
  cases below
  · exact .inl rfl
  · exact .inr rfl

private theorem bot_rel (computation : Except Exception α) :
    (.error .exhausted : Except Exception α) ⊑ computation := FlatOrder.rel.bot

@[partial_fixpoint_monotone] theorem monotone_tryWith [PartialOrder γ]
    (computation : γ → Except Exception α) (next : γ → α → Except Exception β)
    (handler : γ → Exception → Except Exception β)
    (computationMono : monotone computation) (nextMono : monotone next)
    (handlerMono : monotone handler) :
    monotone fun x => tryWith (computation x) (next x) (handler x) := by
  intro x y below
  dsimp only
  rcases rel_cases (computationMono x y below) with bottom | same
  · rw [bottom]; exact bot_rel _
  · rw [← same]
    cases computation x with
    | ok value => exact nextMono x y below value
    | error exception =>
      cases exception
      case exhausted => exact PartialOrder.rel_refl
      all_goals exact handlerMono x y below _

@[partial_fixpoint_monotone] theorem monotone_guard [PartialOrder γ]
    (computation : γ → Except Exception Term) (body next : γ → Unit → Except Exception α)
    (computationMono : monotone computation) (bodyMono : monotone body)
    (nextMono : monotone next) :
    monotone fun x => guard (computation x) (body x) (next x) := by
  apply monotone_tryWith _ _ _ computationMono
  · intro x y below value
    dsimp only
    split
    · exact bodyMono x y below ()
    · exact nextMono x y below ()
  · intro x y below _
    exact nextMono x y below ()

@[partial_fixpoint_monotone] theorem monotone_orElse [PartialOrder γ]
    (left right : γ → Except Exception Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => orElse (left x) (right x) badbool := by
  apply monotone_bind (Except Exception) _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact PartialOrder.rel_refl
  · exact rightMono x y below
  · exact PartialOrder.rel_refl

@[partial_fixpoint_monotone] theorem monotone_andAlso [PartialOrder γ]
    (left right : γ → Except Exception Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => andAlso (left x) (right x) badbool := by
  apply monotone_bind (Except Exception) _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact rightMono x y below
  · exact PartialOrder.rel_refl
  · exact PartialOrder.rel_refl

end Lynx.Except

namespace Lynx.SeqOut
open Lean.Order

instance instPartialOrder : PartialOrder (SeqOut α) :=
  inferInstanceAs (PartialOrder (FlatOrder (.exhausted : SeqOut α)))

noncomputable instance instCCPO : CCPO (SeqOut α) :=
  inferInstanceAs (CCPO (FlatOrder (.exhausted : SeqOut α)))

end Lynx.SeqOut

namespace Lynx.Sequential
open Lean.Order

/-! Sequential computations approximate an environment-transforming computation
pointwise over `Environment` into the flat order on `SeqOut α` with bottom
`SeqOut.exhausted`. Both arguments of `bind` are monotone, so `partial_fixpoint`
proves monotonicity of translated sequential bodies itself. -/

instance instPartialOrder : PartialOrder (Sequential α) :=
  inferInstanceAs (PartialOrder (Environment → SeqOut α))

noncomputable instance instCCPO : CCPO (Sequential α) :=
  inferInstanceAs (CCPO (Environment → SeqOut α))

private theorem rel_cases {left right : SeqOut α} (below : left ⊑ right) :
    left = .exhausted ∨ left = right := by
  change FlatOrder.rel _ _ at below
  cases below
  · exact .inl rfl
  · exact .inr rfl

private theorem bot_rel (out : SeqOut α) : (.exhausted : SeqOut α) ⊑ out := FlatOrder.rel.bot

instance : MonoBind @Sequential where
  bind_mono_left := by
    intro α β f₁ f₂ g below env
    dsimp only [Bind.bind, Sequential.bind]
    rcases rel_cases (below env) with bottom | same
    · rw [bottom]; exact bot_rel _
    · rw [same]; exact PartialOrder.rel_refl
  bind_mono_right := by
    intro α β f g₁ g₂ below env
    dsimp only [Bind.bind, Sequential.bind]
    cases f env with
    | exhausted => exact PartialOrder.rel_refl
    | error _ _ => exact PartialOrder.rel_refl
    | ok v env' => exact below v env'

/-- Fixed-point induction on a `SeqOut` property that holds at `exhausted`. -/
theorem admissible_seqOut_of_bottom (property : SeqOut α → Prop)
    (bottom : property .exhausted) : admissible property :=
  admissible_flatOrder (b := (.exhausted : SeqOut α)) property bottom

/-- Pointwise fixed-point induction at a given initial environment. -/
theorem admissible_at (env : Environment) (property : SeqOut α → Prop)
    (bottom : property .exhausted) :
    admissible (fun computation : Sequential α => property (computation env)) :=
  admissible_apply (fun _ (out : SeqOut α) => property out) env
    (admissible_seqOut_of_bottom property bottom)

/-- Fixed-point induction can establish any pointwise property over `Environment`
that holds at `SeqOut.exhausted`. -/
theorem admissible_of_bottom (property : Environment → SeqOut α → Prop)
    (bottom : ∀ env, property env .exhausted) :
    admissible (fun computation : Sequential α => ∀ env, property env (computation env)) :=
  admissible_pi_apply (fun env (out : SeqOut α) => property env out) fun env =>
    admissible_seqOut_of_bottom (property env) (bottom env)

/-- Postconditions on successful sequential returns hold vacuously at the bottom. -/
theorem admissible_success (post : Environment → α → Environment → Prop) :
    admissible (fun computation : Sequential α =>
      ∀ env value env', computation env = .ok value env' → post env value env') :=
  admissible_of_bottom
    (fun env out => ∀ value env', out = .ok value env' → post env value env')
    fun _ => by simp

theorem admissible_returns1 (post : α₁ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → Sequential β =>
      ∀ a₁ env v env', f a₁ env = .ok v env' → post a₁ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : Sequential β) => ∀ env v env', g env = .ok v env' → post a₁ env v env')
    fun a₁ => admissible_success (post a₁)

theorem admissible_returns2 (post : α₁ → α₂ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → Sequential β =>
      ∀ a₁ a₂ env v env', f a₁ a₂ env = .ok v env' → post a₁ a₂ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → Sequential β) =>
      ∀ a₂ env v env', g a₂ env = .ok v env' → post a₁ a₂ env v env')
    fun a₁ => admissible_returns1 (post a₁)

theorem admissible_returns3 (post : α₁ → α₂ → α₃ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → Sequential β =>
      ∀ a₁ a₂ a₃ env v env', f a₁ a₂ a₃ env = .ok v env' → post a₁ a₂ a₃ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → Sequential β) =>
      ∀ a₂ a₃ env v env', g a₂ a₃ env = .ok v env' → post a₁ a₂ a₃ env v env')
    fun a₁ => admissible_returns2 (post a₁)

theorem admissible_returns4 (post : α₁ → α₂ → α₃ → α₄ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → Sequential β =>
      ∀ a₁ a₂ a₃ a₄ env v env', f a₁ a₂ a₃ a₄ env = .ok v env' → post a₁ a₂ a₃ a₄ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → Sequential β) =>
      ∀ a₂ a₃ a₄ env v env', g a₂ a₃ a₄ env = .ok v env' → post a₁ a₂ a₃ a₄ env v env')
    fun a₁ => admissible_returns3 (post a₁)

theorem admissible_returns5
    (post : α₁ → α₂ → α₃ → α₄ → α₅ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → Sequential β =>
      ∀ a₁ a₂ a₃ a₄ a₅ env v env',
        f a₁ a₂ a₃ a₄ a₅ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → Sequential β) =>
      ∀ a₂ a₃ a₄ a₅ env v env',
        g a₂ a₃ a₄ a₅ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ env v env')
    fun a₁ => admissible_returns4 (post a₁)

theorem admissible_returns6
    (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → Sequential β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ env v env',
        f a₁ a₂ a₃ a₄ a₅ a₆ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → Sequential β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ env v env',
        g a₂ a₃ a₄ a₅ a₆ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ env v env')
    fun a₁ => admissible_returns5 (post a₁)

set_option synthInstance.maxSize 2048 in
theorem admissible_returns7
    (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Sequential β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ env v env',
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → Sequential β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ env v env',
        g a₂ a₃ a₄ a₅ a₆ a₇ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ env v env')
    fun a₁ => admissible_returns6 (post a₁)

set_option synthInstance.maxSize 2048 in
theorem admissible_returns8
    (post : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Environment → β → Environment → Prop) :
    admissible (fun f : α₁ → α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Sequential β =>
      ∀ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ env v env',
        f a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ env v env') :=
  admissible_pi_apply
    (fun a₁ (g : α₂ → α₃ → α₄ → α₅ → α₆ → α₇ → α₈ → Sequential β) =>
      ∀ a₂ a₃ a₄ a₅ a₆ a₇ a₈ env v env',
        g a₂ a₃ a₄ a₅ a₆ a₇ a₈ env = .ok v env' → post a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ env v env')
    fun a₁ => admissible_returns7 (post a₁)

@[partial_fixpoint_monotone] theorem monotone_tryWith [PartialOrder γ]
    (computation : γ → Sequential α) (next : γ → α → Sequential β)
    (handler : γ → Exception → Sequential β)
    (computationMono : monotone computation) (nextMono : monotone next)
    (handlerMono : monotone handler) :
    monotone fun x => tryWith (computation x) (next x) (handler x) := by
  intro x y below env
  dsimp only [tryWith]
  rcases rel_cases (computationMono x y below env) with bottom | same
  · rw [bottom]; exact bot_rel _
  · rw [← same]
    cases computation x env with
    | ok value env' => exact nextMono x y below value env'
    | error exception env' =>
      cases exception
      case exhausted => exact PartialOrder.rel_refl
      all_goals exact handlerMono x y below _ env'
    | exhausted => exact PartialOrder.rel_refl

@[partial_fixpoint_monotone] theorem monotone_guard [PartialOrder γ]
    (computation : γ → Sequential Term) (body next : γ → Unit → Sequential α)
    (computationMono : monotone computation) (bodyMono : monotone body)
    (nextMono : monotone next) :
    monotone fun x => guard (computation x) (body x) (next x) := by
  apply monotone_tryWith _ _ _ computationMono
  · intro x y below value
    dsimp only
    split
    · exact bodyMono x y below ()
    · exact nextMono x y below ()
  · intro x y below _
    exact nextMono x y below ()

@[partial_fixpoint_monotone] theorem monotone_orElse [PartialOrder γ]
    (left right : γ → Sequential Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => orElse (left x) (right x) badbool := by
  apply monotone_bind @Sequential _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact PartialOrder.rel_refl
  · exact rightMono x y below
  · exact PartialOrder.rel_refl

@[partial_fixpoint_monotone] theorem monotone_andAlso [PartialOrder γ]
    (left right : γ → Sequential Term) (badbool : Bool) (leftMono : monotone left)
    (rightMono : monotone right) :
    monotone fun x => andAlso (left x) (right x) badbool := by
  apply monotone_bind @Sequential _ _ leftMono
  intro x y below value
  dsimp only
  split
  · exact rightMono x y below
  · exact PartialOrder.rel_refl
  · exact PartialOrder.rel_refl

end Lynx.Sequential
