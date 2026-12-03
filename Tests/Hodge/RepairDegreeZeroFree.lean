import Tests.Hodge.RepairedQuantifier
import Tests.Hodge.RepairCompatibility
import Tests.Hodge.RepairDegreeZeroFix
import Tests.Hodge.DegreeZeroProvable

/-!
# The repaired statement is TRUE at degree zero -- unconditionally in that degree

A repair that dropped degree zero might leave the remaining degrees fine while making degree zero
*unprovable* (or worse, silently false).  `IsRepaired` exempts `p = 0` from the **anchor**, not from the
**statement**: the Clay containment is still required there, and it is already proved for every
canonical realization in `DegreeZeroProvable.lean`.

So the exemption costs nothing.  This file makes that explicit, at the repaired level:

* `repaired_degree_zero_free` -- a repaired realization satisfies the degree-zero containment for
  free: no anchor at `p = 0` is needed, because canonicality already supplies the spanning.
* `repaired_statement_splits` -- the repaired statement splits cleanly into "degree zero, automatic"
  and "positive degrees, the open content".  That is the reduction the anchor was supposed to make
  possible, and it holds.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.RepairDegreeZeroFree

/-- **Degree zero costs nothing.**  Given only canonicality -- which every repaired realization has --
the degree-zero Clay containment already holds.  So exempting `p = 0` from the anchor loses nothing:
the statement is still discharged there. -/
theorem repaired_degree_zero_free (R : HodgeTheoryRealization.{0, 0, 0})
    (h : Tests.Hodge.RepairedQuantifier.IsRepaired R) (X : SmoothProjectiveVariety ℂ) :
    (R.assignment.data X).hodge_class 0 ≤ (R.assignment.data X).algebraic_cohomology 0 :=
  Tests.Hodge.DegreeZeroProvable.canonical_hodgeConjecture_degree_zero R
    (Tests.Hodge.RepairedQuantifier.repaired_is_canonical R h) X

/-- **The reduction, at the repaired level.**  A repaired realization satisfies the Clay containment
in every degree **iff** it satisfies it in every positive degree -- degree zero being automatic in
both directions. -/
theorem repaired_statement_splits (R : HodgeTheoryRealization.{0, 0, 0})
    (h : Tests.Hodge.RepairedQuantifier.IsRepaired R) :
    (∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
        (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p) ↔
      (∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ), p ≠ 0 →
        (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p) := by
  constructor
  · intro hall X p _
    exact hall X p
  · intro hpos X p
    by_cases hp : p = 0
    · subst hp
      exact repaired_degree_zero_free R h X
    · exact hpos X p hp

/-- **The repaired statement, restated.**  Because degree zero is free, the repaired global statement
is equivalent to the positive-degree demand alone -- exactly the shape of the open problem. -/
theorem clayHodgeRepaired_iff_positive_degrees :
    Tests.Hodge.RepairedQuantifier.ClayHodgeRepaired ↔
      ∀ (R : HodgeTheoryRealization.{0, 0, 0}),
        Tests.Hodge.RepairedQuantifier.IsRepaired R →
          ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ), p ≠ 0 →
            (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p := by
  constructor
  · intro h R hR X p _
    exact (Tests.Hodge.RepairedQuantifier.repaired_iff_hodge_class_le.mp h R hR) X p
  · intro h
    refine Tests.Hodge.RepairedQuantifier.repaired_iff_hodge_class_le.mpr ?_
    intro R hR X p
    by_cases hp : p = 0
    · subst hp
      exact repaired_degree_zero_free R hR X
    · exact h R hR X p hp

end Tests.Hodge.RepairDegreeZeroFree