import Tests.Hodge.ProperModel

/-!
# The two properties a faithful Hodge theory needs are independent, and both realisable

`Variety.lean` already has flat synthetic models and `ProperModel.lean` adds a proper one.  Comparing
them makes the design space explicit:

| model | cycle classes span every degree | some positive degree proper |
| :-- | :-- | :-- |
| `zero_hodge_data` | only degree 0 | no |
| `inflateData d` | never | no |
| `Tests.Hodge.ProperModel.modelData` | only degree 0 | **yes** |
| `finite_rational_hodge_data m` | **every degree** | no |

The two properties are **independent and both available**: nothing in the interface couples them.
`finite_rational_hodge_data` gives full span in every degree, and `Tests.Hodge.ProperModel.modelData` gives
properness in a positive degree.  A faithful Hodge theory needs each in the right place -- full span
exactly where the conjecture claims it, properness where transcendental classes are -- and the
interface has no field relating the two.  That missing relation is the same missing numerical anchor.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ModelZoo

universe u1 u2 u3

/-- Full span in every degree is obtainable. -/
theorem finite_model_full_span (m : ℕ) (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (finite_rational_hodge_data m X).algebraic_cohomology p = ⊤ :=
  FiniteRationalHodgeData.algebraic_eq_top m X p

/-- A model that spans everything has every rational class as a Hodge class, so it is never proper. -/
theorem finite_model_never_proper (m : ℕ) (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (finite_rational_hodge_data m X).hodge_class p = ⊤ :=
  FiniteRationalHodgeData.hodge_class_eq_top m X p

/-- Properness in a positive degree is obtainable. -/
theorem proper_model_proper (X : SmoothProjectiveVariety ℂ) :
    (Tests.Hodge.ProperModel.modelData X).hodge_class 1 ≠ ⊤ :=
  Tests.Hodge.ProperModel.modelData_proper X

/-- The proper model spans only in degree zero, so its properness is not vacuous. -/
theorem proper_model_not_full_span (X : SmoothProjectiveVariety ℂ) (p : ℕ) (hp : p ≠ 0) :
    (Tests.Hodge.ProperModel.modelData X).algebraic_cohomology p = ⊥ := by
  rw [HodgeData.algebraic_cohomology]
  have hz : ∀ Z : (Tests.Hodge.ProperModel.modelData X).algebraic_cycle p,
      (Tests.Hodge.ProperModel.modelData X).cycle_class p Z = 0 := by
    intro Z
    show (if p = 0 then Z else (0 : ℚ)) = (0 : ℚ)
    rw [if_neg hp]
  rw [Submodule.span_eq_bot]
  intro x hx
  obtain ⟨Z, rfl⟩ := hx
  exact hz Z

/-- **Independence, stated as a conjunction of witnesses.**  A package can span every degree (and
therefore never be proper), while another can be proper in a positive degree (and therefore fail to
span there).  Neither condition implies the other. -/
theorem span_and_properness_are_independent (X : SmoothProjectiveVariety ℂ) :
    ((∀ p : ℕ, (finite_rational_hodge_data 1 X).algebraic_cohomology p = ⊤) ∧
      (finite_rational_hodge_data 1 X).hodge_class 1 = ⊤) ∧
    ((Tests.Hodge.ProperModel.modelData X).algebraic_cohomology 1 = ⊥ ∧
      (Tests.Hodge.ProperModel.modelData X).hodge_class 1 ≠ ⊤) :=
  ⟨⟨fun p => finite_model_full_span 1 X p, finite_model_never_proper 1 X 1⟩,
    ⟨proper_model_not_full_span X 1 one_ne_zero, proper_model_proper X⟩⟩

end Tests.Hodge.ModelZoo