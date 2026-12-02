import Tests.Hodge.DegreeZeroProvable
import Tests.Hodge.FundamentalClassSharpening

/-!
# The degree-zero anchors are jointly consistent

`IsCanonical` carries two degree-zero anchors:

* `degree_zero_cycles_span` -- degree-zero cycles span the whole group;
* `fundamental_class_nontrivial` -- a pointed variety has a nonzero degree-zero class.

The span anchor alone is vacuous if `H^0` is trivial, so the pair is what actually pins degree zero
to the geometric answer `H^0 ≅ ℚ`.  This file records that jointly they force nontriviality, and
that the span anchor does not supply it on its own.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.AnchorConsistency

universe u1 u2 u3

open Tests.Hodge.StatementIsVacuous (specVariety) in
/-- **The two degree-zero anchors together force `H^0` to be nontrivial.** -/
theorem degree_zero_anchors_force_nontrivial (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) :
    ∃ X : SmoothProjectiveVariety ℂ, Nonempty X.realization.points ∧
      Nontrivial ((R.assignment.data X).cohomology_q 0) :=
  ⟨specVariety,
    Tests.Hodge.FundamentalClassSharpening.spec_variety_has_point,
    (by
      obtain ⟨Z, hZ⟩ := hR.fundamental_class_nontrivial specVariety
        Tests.Hodge.FundamentalClassSharpening.spec_variety_has_point
      exact ⟨(R.assignment.data specVariety).cycle_class 0 Z, 0, hZ⟩)⟩

/-! ### The span anchor alone is satisfiable but says nothing about nonzero classes

The zero-cohomology model has `algebraic_cohomology 0 = ⊤` (its only element is `0`), so the span
anchor holds for trivial reasons.  Hence `degree_zero_cycles_span` genuinely needs the second
anchor to be meaningful. -/

/-- The zero-cohomology model satisfies the span shape, trivially. -/
theorem zero_model_span_shape (X : SmoothProjectiveVariety ℂ) :
    (zero_hodge_data X).algebraic_cohomology 0 = ⊤ := by
  rw [eq_top_iff]
  intro x _
  -- The group is a subsingleton, so the zero combination already represents `x`.
  have hx : x = 0 := @Subsingleton.elim _ (inferInstanceAs (Subsingleton ZeroCohomology)) x 0
  rw [hx]
  exact (HodgeData.mem_algebraic_cohomology_iff_cycle_span (zero_hodge_data X) 0 0).mpr
    ⟨0, by simp [VarietyDefinition.HodgeData.cycle_class_combination]⟩

/-- And every degree-zero class in that model is zero, so the span anchor alone cannot supply
a nonzero class. -/
theorem zero_model_no_nonzero_class (X : SmoothProjectiveVariety ℂ)
    (Z : (zero_hodge_data X).algebraic_cycle 0) :
    (zero_hodge_data X).cycle_class 0 Z = 0 := rfl

end Tests.Hodge.AnchorConsistency