import Tests.Hodge.ConstraintLedger
import Tests.Hodge.DegreeZeroProvable

/-!
# The Clay statement reduces to degrees `p ≥ 1`

`Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le` rewrites `ClayStatement` as the
degreewise containment `hodge_class p ≤ algebraic_cohomology p`, and
`Tests.Hodge.DegreeZeroProvable.canonical_hodgeConjecture_degree_zero` proves that containment at
`p = 0` for every canonical realization.

Together these mean the open problem is **only** about degrees `p ≥ 1`.  This file states that
reduction outright, so the residue of the conjecture is isolated in one theorem rather than spread
across a conjunction.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ClayReducesToOne

universe u1 u2 u3

/-- **The Clay statement follows from the positive degrees alone.**  Degree zero is discharged
rather than assumed. -/
theorem clayStatement_of_positive_degrees (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical)
    (hpos : ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ), 1 ≤ p →
      (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p) :
    R.ClayStatement := by
  rw [Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le]
  intro X p
  by_cases hp : p = 0
  · subst hp
    exact Tests.Hodge.DegreeZeroProvable.canonical_hodgeConjecture_degree_zero R hR X
  · exact hpos X p (by omega)

/-- The negation-friendly form: to refute `ClayHodge` it suffices to find one canonical realization
and one **positive** degree where the containment fails. -/
theorem not_clayHodge_of_positive_failure
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical)
    (X : SmoothProjectiveVariety ℂ) (p : ℕ) (hp : 1 ≤ p)
    (hfail : ¬ (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p) :
    ¬ ClayHodge.{u1, u2, u3} := by
  intro hclay
  have hstmt : R.ClayStatement := hclay R hR
  rw [Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le] at hstmt
  exact hfail (hstmt X p)

end Tests.Hodge.ClayReducesToOne