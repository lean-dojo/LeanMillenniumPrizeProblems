import Tests.Hodge.RepairCompatibility
import Tests.Hodge.DimensionAnchor
import Tests.Hodge.PropernessNotEnough

/-!
# The universal quantifier is necessary -- now proved at the RATIONAL level

`DimensionAnchor` proved the complex-side form's existence version is satisfied by `mixedData`
(`mixedData_numProper_one`) while the universal version is not.  But the complex-side comparison was
shown insufficient (`complex_dimension_does_not_bound_rational_classes`), so that did not establish
anything about the *corrected* (rational) anchor.

This file closes that gap at the rational level:

* `mixedData_ratProper_one` -- `mixedData` satisfies `RatProper` at degree 1 (existence form holds),
* `mixedData_not_ratProper_two` -- and violates it at degree 2 (universal form fails),
* `existence_anchor_is_not_a_repair` -- **and the conjecture fails at that very package**, by the
  degree-2 cycle span being the line `ℚ · e₀` only.

So an anchor of the form `∃ p ≠ 0, RatProper d p` does **not** repair the over-strength: a package can
satisfy it and still fail the conjecture.  Only the universal form does.  That is now machine-checked
for the anchor that survived the rational-side correction.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ExistenceAnchorNotEnough

/-- The reference package, abbreviated. -/
noncomputable abbrev mixed := Tests.Hodge.PropernessNotEnough.mixedData
  (Tests.Hodge.StatementIsVacuous.specVariety)

/-- `mixedData` satisfies the **rational** anchor at degree 1: existence form holds. -/
theorem mixedData_ratProper_one : Tests.Hodge.DimensionAnchor.RatProper mixed 1 := by
  unfold Tests.Hodge.DimensionAnchor.RatProper
  have hbot : mixed.hodge_class 1 = ⊥ := by
    have hsub : mixed.hodge_subspace (2 * 1) 1 1 = ⊥ := by
      rw [Tests.Hodge.PropernessNotEnough.mixedData_subspace,
        Tests.Hodge.PropernessNotEnough.mixedSubspace_bot_of_ne]
      · rfl
      · rintro ⟨h1, -, -⟩
        omega
    exact Tests.Hodge.ProperModel.hodge_class_eq_bot_of_summand_bot mixed 1 hsub
      (Tests.Hodge.PropernessNotEnough.mixedData_extension_injective _ 2)
  rw [hbot]
  show Module.finrank ℚ (⊥ : Submodule ℚ (Fin 2 → ℚ)) < Module.finrank ℚ (Fin 2 → ℚ)
  simp

/-- `mixedData` **violates** the anchor at degree 2: the universal form fails. -/
theorem mixedData_not_ratProper_two : ¬ Tests.Hodge.DimensionAnchor.RatProper mixed 2 := by
  intro h
  unfold Tests.Hodge.DimensionAnchor.RatProper at h
  rw [Tests.Hodge.PropernessNotEnough.mixedData_hodge_class_formula, if_pos rfl] at h
  rw [show Module.finrank ℚ (⊤ : Submodule ℚ (mixed.cohomology_q (2 * 2)))
      = Module.finrank ℚ (mixed.cohomology_q (2 * 2)) from by simp] at h
  exact lt_irrefl _ h

/-- **The existence-style anchor does not repair.**  A package satisfies `∃ p ≠ 0, RatProper` and yet
the Hodge conjecture fails there -- so quantifying the anchor universally is what does the work, now
established for the rational anchor rather than only for the complex-side one. -/
theorem existence_anchor_is_not_a_repair :
    (∃ p : ℕ, p ≠ 0 ∧ Tests.Hodge.DimensionAnchor.RatProper mixed p) ∧
      ¬ _root_.MillenniumHodge.HodgeConjecture
        (Tests.Hodge.StatementIsVacuous.specVariety) mixed :=
  ⟨⟨1, by decide, mixedData_ratProper_one⟩,
    Tests.Hodge.PropernessNotEnough.mixedData_not_hodgeConjecture
      (Tests.Hodge.StatementIsVacuous.specVariety)⟩

end Tests.Hodge.ExistenceAnchorNotEnough