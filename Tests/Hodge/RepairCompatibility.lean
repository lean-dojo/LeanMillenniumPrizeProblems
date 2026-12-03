import Tests.Hodge.RepairDegreeZeroFix
import Tests.Hodge.ProperModel
import Tests.Hodge.DimensionAnchor

/-!
# The corrected repair is compatible with faithful degree-zero structure

Last round's defect was that the repair predicate was **empty** on the geometry it described: with
`H^{0,0} = H^0` forced, the strict inequality at `p = 0` cannot hold
(`RepairDegreeZeroFix.repair_all_degrees_incompatible_with_full_h_zero`).

This file closes that loop by exhibiting a package that has **both**:

* `H^{0,0} = ⊤` -- the faithful degree-zero structure, and
* `RatProper` in every positive degree -- the anchor the repair conjoins.

So the corrected predicate is not merely less broken -- it is **satisfiable on faithful data**, which
the previous version was not.  That is the difference between "we removed a contradicting conjunct" and
"we removed it and the result is still non-empty".

Caveat, stated: `modelData` is **not canonical** (its cycle-class map vanishes in positive degrees,
`modelData_algebraic_bot_of_pos`), so this does **not** prove `IsRepaired` is inhabited.  It proves the
*data-level* compatibility, which is what last round's defect was about.  The realizational
inhabitance obligation is unchanged.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.RepairCompatibility

universe u1 u2 u3

/-- `modelData` has faithful degree-zero structure: `H^{0,0}` is the whole degree-zero group. -/
theorem modelData_h_zero_zero_top (X : SmoothProjectiveVariety ℂ) :
    (Tests.Hodge.ProperModel.modelData X).hodge_subspace (2 * 0) 0 0 = ⊤ := by
  rw [Tests.Hodge.ProperModel.modelData_subspace]
  exact Tests.Hodge.ProperModel.modelSubspace_zero 0

/-- And it satisfies the rational anchor in every positive degree. -/
theorem modelData_ratProper_of_pos (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    Tests.Hodge.DimensionAnchor.RatProper (Tests.Hodge.ProperModel.modelData X) p := by
  unfold Tests.Hodge.DimensionAnchor.RatProper
  rw [Tests.Hodge.ProperModel.modelData_hodge_class_bot X hp]
  show Module.finrank ℚ (⊥ : Submodule ℚ ℚ) < Module.finrank ℚ ℚ
  simp

/-- **The compatibility, stated as one conjunction.**  A single package carries the faithful
degree-zero structure and the positive-degree anchor simultaneously -- which is exactly what last
round's all-degrees form could not do. -/
theorem faithful_zero_and_positive_anchor_coexist (X : SmoothProjectiveVariety ℂ) :
    (Tests.Hodge.ProperModel.modelData X).hodge_subspace (2 * 0) 0 0 = ⊤ ∧
      ∀ p : ℕ, p ≠ 0 →
        Tests.Hodge.DimensionAnchor.RatProper (Tests.Hodge.ProperModel.modelData X) p :=
  ⟨modelData_h_zero_zero_top X, fun _ hp => modelData_ratProper_of_pos X hp⟩

/-- **Why the exemption is load-bearing.**  On that same package the OLD all-degrees form fails, so the
correction is not cosmetic: it is the difference between an empty predicate and a non-empty one. -/
theorem old_form_fails_on_same_package (X : SmoothProjectiveVariety ℂ) :
    ¬ (∀ p : ℕ, Tests.Hodge.DimensionAnchor.RatProper
        (Tests.Hodge.ProperModel.modelData X) p) :=
  fun hall => Tests.Hodge.RepairDegreeZeroFix.anchor_fails_at_zero_of_full_h_zero
    (Tests.Hodge.ProperModel.modelData X) (modelData_h_zero_zero_top X) (hall 0)

/-- **And the negation is witnessed only at degree zero** -- the positive degrees are fine, which is
the point: the defect was localised exactly at `p = 0`. -/
theorem failure_localised_at_zero (X : SmoothProjectiveVariety ℂ) :
    (¬ Tests.Hodge.DimensionAnchor.RatProper (Tests.Hodge.ProperModel.modelData X) 0) ∧
      (∀ p : ℕ, p ≠ 0 →
        Tests.Hodge.DimensionAnchor.RatProper (Tests.Hodge.ProperModel.modelData X) p) :=
  ⟨Tests.Hodge.RepairDegreeZeroFix.anchor_fails_at_zero_of_full_h_zero
      (Tests.Hodge.ProperModel.modelData X) (modelData_h_zero_zero_top X),
    fun _ hp => modelData_ratProper_of_pos X hp⟩

end Tests.Hodge.RepairCompatibility
