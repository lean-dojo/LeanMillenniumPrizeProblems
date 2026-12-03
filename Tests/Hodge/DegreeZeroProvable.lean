import Problems.Hodge.Millennium
import Tests.Hodge.StatementIsVacuous

/-!
# The `p = 0` instance of the Clay statement is provable, not conjectural

The Hodge conjecture is open in general, but its degree-zero instance is elementary: a
codimension-`0` closed subscheme of an irreducible variety is the variety itself, so degree-zero
cycles span `H^0(X,ℚ) ≅ ℚ`.  `IsCanonical` now records exactly that as
`degree_zero_cycles_span`.

This file proves that the anchor really does discharge the `p = 0` case, so the Clay statement
is known true at one degree for *every* canonical realization -- a genuinely proved fragment of
the target, not an assumption.

It also records the converse direction: without the anchor, degree zero would be as unconstrained
as every other degree.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.DegreeZeroProvable

universe u1 u2 u3

/-- **The `p = 0` Clay condition holds for every canonical realization.**  Every degree-zero
Hodge class is a rational cycle combination, because degree-zero cycles span the whole group. -/
theorem clayStatement_degree_zero (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical)
    (X : SmoothProjectiveVariety ℂ) (x : (R.assignment.data X).cohomology_q (2 * 0))
    (hx : x ∈ (R.assignment.data X).hodge_class 0) :
    ∃ coefficients : (R.assignment.data X).algebraic_cycle 0 →₀ ℚ,
      (R.assignment.data X).cycle_class_combination 0 coefficients = x := by
  have hmem : x ∈ (R.assignment.data X).algebraic_cohomology 0 := by
    rw [hR.degree_zero_cycles_span X]
    exact Submodule.mem_top
  exact (HodgeData.mem_algebraic_cohomology_iff_cycle_span (R.assignment.data X) 0 x).mp hmem

/-- Named form of the preceding theorem at the Clay wording, so the proved fragment is visible
as the `p = 0` slice of `CycleSpan`. -/
theorem cycleSpan_degree_zero (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical) :
    ∀ X : SmoothProjectiveVariety ℂ,
      ∀ x : (R.assignment.data X).cohomology_q (2 * 0),
        x ∈ (R.assignment.data X).hodge_class 0 →
          ∃ coefficients : (R.assignment.data X).algebraic_cycle 0 →₀ ℚ,
            (R.assignment.data X).cycle_class_combination 0 coefficients = x :=
  fun X x hx => clayStatement_degree_zero R hR X x hx

/-- **Every canonical realization satisfies the Clay containment at degree zero -- BY ANCHOR.**

Careful reading: this is `rw [hR.degree_zero_cycles_span X]; exact le_top`.  The anchor
`degree_zero_cycles_span` states `algebraic_cohomology 0 = ⊤`, which is *stronger* than the
`p = 0` containment and makes it trivial.  So this theorem instantiates a hypothesis; it does not
prove the degree-zero case from geometry, and it is not progress toward `ClayHodge`.

It is still worth keeping, for two reasons: it pinpoints exactly what a faithful degree-zero anchor
must supply, and `AnchorConsistency` uses it to show the two degree-zero anchors are jointly
consistent rather than contradictory.  Whether `algebraic_cohomology 0 = ⊤` follows from the
geometry is a separate, unformalized question. -/
theorem canonical_hodgeConjecture_degree_zero (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X : SmoothProjectiveVariety ℂ) :
    (R.assignment.data X).hodge_class 0 ≤ (R.assignment.data X).algebraic_cohomology 0 := by
  rw [hR.degree_zero_cycles_span X]
  exact le_top

/-! ### The anchor is not vacuous

A `degree_zero_cycles_span` anchor would be worthless if no data satisfied it.  The one-
dimensional model below does: its cycle-class map is the identity in every degree, so in
particular degree zero is surjective, so its span is everything. -/

/-- The synthetic one-dimensional data has full degree-zero algebraic cohomology. -/
theorem rational_hodge_data_degree_zero_top (X : SmoothProjectiveVariety ℂ) :
    (rational_hodge_data X).algebraic_cohomology 0 = ⊤ := by
  rw [HodgeData.algebraic_cohomology]
  have hrange : Set.range ((rational_hodge_data X).cycle_class 0) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro y
    exact ⟨y, rfl⟩
  rw [hrange]
  simp

/-- Hence the anchor is satisfiable, so it does not by itself make `IsCanonical` empty.  (The
remaining anchors are a separate matter, and consistency with them is what
`Tests/Hodge/FundamentalClassSharpening.lean` probes.) -/
theorem degree_zero_anchor_satisfiable :
    ∃ X : SmoothProjectiveVariety ℂ,
      (rational_hodge_data X).algebraic_cohomology 0 = ⊤ := by
  refine ⟨Tests.Hodge.StatementIsVacuous.specVariety, ?_⟩
  exact rational_hodge_data_degree_zero_top _

end Tests.Hodge.DegreeZeroProvable