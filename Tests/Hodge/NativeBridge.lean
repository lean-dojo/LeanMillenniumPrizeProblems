import Tests.Hodge.FundamentalClassSharpening
import Tests.Hodge.DegreeZeroProvable

/-!
# From the abstract anchors to a fact about Mathlib's singular homology

The `IsCanonical` anchors are stated inside the abstract `HodgeData` interface.
`rational_cohomology_is_betti` is the bridge out of it: the assigned rational cohomology is
linearly equivalent to `bettiCohomology`, which is built from Mathlib's
`AlgebraicTopology.singularHomologyFunctor`.

Combining that bridge with `fundamental_class_nontrivial` yields a statement about the *native*
object: for a variety with a complex point, `H^0` of the singular homology of its complex points has
nonzero rational cohomology.  That is a real geometric fact, reached from the interface only through
the anchors -- free data cannot fake it.

Note what this does and does not do.  It transfers a *nontriviality* conclusion; it does not prove
inhabitance, since it starts from `IsCanonical`.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.NativeBridge

universe u1 u2 u3

/-- A nonzero cycle class forces the containing rational cohomology group to be nontrivial. -/
theorem nontrivial_of_nonzero_cycle_class {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X)
    (h : ∃ Z : d.algebraic_cycle 0, d.cycle_class 0 Z ≠ 0) :
    Nontrivial (d.cohomology_q 0) := by
  obtain ⟨Z, hZ⟩ := h
  exact ⟨d.cycle_class 0 Z, 0, hZ⟩

/-- A nonzero rational class stays nonzero after complexification, since the realization records
injective extension of scalars. -/
theorem complexification_ne_zero (R : HodgeTheoryRealization.{u1, u2, u3})
    {X : SmoothProjectiveVariety ℂ} {Z : (R.assignment.data X).algebraic_cycle 0}
    (hZ : (R.assignment.data X).cycle_class 0 Z ≠ 0) :
    (R.assignment.data X).extension_of_scalars_qc 0
      ((R.assignment.data X).cycle_class 0 Z) ≠ 0 :=
  fun hzero => hZ (R.extension_injective X 0 (by
    rw [map_zero]
    exact hzero))

/-- **The native conclusion.**  A canonical realization of a variety with a complex point makes
`H^0` of Mathlib's singular homology rationally nontrivial. -/
theorem canonical_betti_zero_nontrivial (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X : SmoothProjectiveVariety ℂ)
    (hX : Nonempty X.realization.points) : Nontrivial (bettiCohomology ℚ X 0) := by
  have hne : ∃ Z : (R.assignment.data X).algebraic_cycle 0,
      (R.assignment.data X).cycle_class 0 Z ≠ 0 := hR.fundamental_class_nontrivial X hX
  haveI : Nontrivial ((R.assignment.data X).cohomology_q 0) :=
    nontrivial_of_nonzero_cycle_class (R.assignment.data X) hne
  obtain ⟨e⟩ := hR.rational_cohomology_is_betti X 0
  exact e.symm.nontrivial

/-- The same transfer for the complex side, via injective complexification. -/
theorem canonical_complex_betti_zero_nontrivial (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X : SmoothProjectiveVariety ℂ)
    (hX : Nonempty X.realization.points) : Nontrivial (bettiCohomology ℂ X 0) := by
  obtain ⟨Z, hZ⟩ := hR.fundamental_class_nontrivial X hX
  have hcne : (R.assignment.data X).extension_of_scalars_qc 0
      ((R.assignment.data X).cycle_class 0 Z) ≠ 0 :=
    complexification_ne_zero R hZ
  haveI : Nontrivial ((R.assignment.data X).cohomology_c 0) :=
    ⟨(R.assignment.data X).extension_of_scalars_qc 0
      ((R.assignment.data X).cycle_class 0 Z), 0, hcne⟩
  obtain ⟨e⟩ := hR.complex_cohomology_is_betti X 0
  exact e.symm.nontrivial

end Tests.Hodge.NativeBridge