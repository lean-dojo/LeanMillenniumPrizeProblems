import Problems.Hodge.Millennium

/-!
# Second vacuity audit: what would make `IsCanonical` inhabited, and why it is hard

`ClayHodge` quantifies over canonical realizations.  Quantifying over an empty class would make it
vacuously true again, so the interface needs at least one canonical realization for its statement to
carry content.  This file records precisely where that obligation bites.

The three `IsCanonical` fields demand:

1. rational and complex cohomology linearly equivalent to `bettiCohomology` of `X(ℂ)`;
2. algebraic cycles equivalent, codimension-indexed, to closed subschemes;
3. a nonzero cycle class, plus pairwise-disjoint Hodge summands.

Field 1 is the wall: `bettiCohomology` is built from Mathlib's singular **homology** of the
analytically realised `X(ℂ)`, and Mathlib offers no singular **cohomology** -- in this checkout
`Mathlib/AlgebraicTopology/SingularHomology/` contains `Basic`, `HomologyZero`,
`HomotopyInvariance` and `HomotopyInvarianceTopCat` and nothing else.  Providing a
`nonempty` instance is therefore not a bookkeeping step.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.VacuityObstruction

universe u1 u2 u3

/-- A canonical realization is *exactly* the object whose cohomology is Betti cohomology.  Recorded
so that any claimed inhabitance proof has to exhibit these three equivalences and not just some
`HodgeData` value. -/
theorem canonical_gives_betti_equivalences (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) :
    (∀ (X : SmoothProjectiveVariety ℂ) (n : ℕ),
      Nonempty ((R.assignment.data X).cohomology_q n ≃ₗ[ℚ] bettiCohomology ℚ X n)) ∧
    (∀ (X : SmoothProjectiveVariety ℂ) (n : ℕ),
      Nonempty ((R.assignment.data X).cohomology_c n ≃ₗ[ℂ] bettiCohomology ℂ X n)) :=
  ⟨hR.rational_cohomology_is_betti, hR.complex_cohomology_is_betti⟩

/-- Consequently a canonical realization forces every assigned cohomology group to be linearly
equivalent to a Betti group.  In particular the abstract `HodgeData` is *not* free once `IsCanonical`
holds: its cohomology is pinned up to linear equivalence. -/
theorem canonical_pins_cohomology_up_to_linear_equiv
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical)
    (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Nonempty ((R.assignment.data X).cohomology_q n ≃ₗ[ℚ] bettiCohomology ℚ X n) :=
  hR.rational_cohomology_is_betti X n

/-- **The obstruction, stated sharply.**  A canonical realization must have a nonzero cycle class
while its cohomology is linearly equivalent to Betti cohomology.  So *some* degree of the Betti
cohomology of *some* variety has to be nontrivial.

This theorem records that the requirement is real rather than bookkeeping.  It does **not** claim
that the requirement is unmeetable: `Tests/Hodge/InhabitanceLedger.lean` shows the Betti object and
its module structures are available in this library.  What is still missing is the uniform-scope
content -- a Hodge decomposition for every variety and degree at once, a geometric cycle-class map,
and a codimension for `IdealSheafData`. -/
theorem canonical_needs_nontrivial_betti
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical) :
    ∃ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
      Nontrivial ((R.assignment.data X).cohomology_q (2 * p)) := by
  obtain ⟨X, p, Z, hZ⟩ := hR.cycle_class_nontrivial
  refine ⟨X, p, ?_⟩
  -- The nonzero class and the zero class are distinct, so the group is nontrivial.
  exact ⟨(R.assignment.data X).cycle_class p Z, 0, hZ⟩

end Tests.Hodge.VacuityObstruction
