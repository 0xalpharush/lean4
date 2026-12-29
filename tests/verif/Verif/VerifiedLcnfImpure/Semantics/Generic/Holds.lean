module

/-!
Infrastructure around the `Option.Holds` combinator.
-/

@[expose] public section

/--
Equivalent to `Option.getD False`.
-/
def Option.Holds : Option Prop → Prop
  | some p => p
  | none => False

namespace Option

@[simp, grind =] theorem Holds_some (p : Prop) : (some p).Holds ↔ p := .rfl

@[simp, grind =] theorem Holds_none : (none : Option Prop).Holds ↔ False := .rfl

@[simp, grind =] theorem Holds_pure (p : Prop) : (pure p : Option Prop).Holds ↔ p := .rfl

@[simp, grind =] theorem Holds_bind {α} (o : Option α) (f : α → Option Prop)
    : (o >>= f).Holds ↔ ∃ a, o = some a ∧ (f a).Holds := by
  cases o <;> simp [Holds]

@[simp, grind =] theorem Holds_optionBind {α} (o : Option α) (f : α → Option Prop)
    : (o.bind f).Holds ↔ ∃ a, o = some a ∧ (f a).Holds := by
  cases o <;> simp [Holds]

theorem Holds.mono_bind {α} {o : Option α} {f g : α → Option Prop}
    (h : ∀ a, (f a).Holds → (g a).Holds) : (o >>= f).Holds → (o >>= g).Holds := by
  simp only [Holds_bind]
  exact fun ⟨a, ha, hf⟩ => ⟨a, ha, h a hf⟩

end Option
