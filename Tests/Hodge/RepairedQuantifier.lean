import Tests.Hodge.DimensionAnchor
import Tests.Hodge.ClayOverstrength
import Tests.Hodge.StatementIsVacuous
import Tests.Hodge.ConstraintLedger

/-!
# What the corrected anchor does to the quantified statement

`DimensionAnchor.lean` states the rational-side per-degree bound and proves the three properties a
repair needs.  This file applies it to the **quantified** statement: `ClayHodge` ranges over canonical
realizations, so a repair has to be phrased there, as a restriction on that class -- not on one package.

The pattern is the one `InflationInvariance.lean` established: a repair is a **conjunct** on
`IsCanonical`, never a replacement.  Conjoining keeps every existing anchor (which is what
`inflateRealization_isCanonical` exploits) while excluding the inflated packages (which is what the
anchor must do).

* `repaired_is_canonical` -- the repaired class is a sub-class of canonical realizations.
* `not_repaired_all_inflations` -- no inflation of any realization is repaired.
* `inflation_escape_blocked` -- the exact step `ClayOverstrength` used is no longer available.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.RepairedQuantifier

/-- **The repaired class of realizations.**  Canonical, plus the rational-side per-degree bound in
every variety and every **positive** degree.

Degree zero is deliberately exempt: a faithful Hodge decomposition has `H^{0,0} = H^0`, the whole
degree-zero group, so the strict inequality cannot hold there.  `RepairDegreeZeroFix.lean` proves that
demanding it at `p = 0` makes the class empty -- the exemption is forced, not a convenience.

A conjunction on the existing class: it restricts, it does not redefine. -/
def IsRepaired (R : HodgeTheoryRealization.{0, 0, 0}) : Prop :=
  R.IsCanonical ∧ ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
    p ≠ 0 → Tests.Hodge.DimensionAnchor.RatProper (R.assignment.data X) p

/-- The repaired class sits inside the canonical one, so earlier results stay valid under the repair. -/
theorem repaired_is_canonical (R : HodgeTheoryRealization.{0, 0, 0})
    (h : IsRepaired R) : R.IsCanonical :=
  h.1

/-- **Every inflation violates the repair.**  Inflation makes the Hodge class space `⊤`, so its
rational dimension equals the ambient one and the strict inequality fails. -/
theorem not_repaired_inflation (R : HodgeTheoryRealization.{0, 0, 0})
    (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper
      ((Tests.Hodge.ClayOverstrength.inflateRealization R).assignment.data X) p :=
  Tests.Hodge.DimensionAnchor.ratAnchor_blocks_inflation (R.assignment.data X) p

/-- **No inflation of any realization is repaired.** -/
theorem not_repaired_all_inflations (R : HodgeTheoryRealization.{0, 0, 0}) :
    ¬ IsRepaired (Tests.Hodge.ClayOverstrength.inflateRealization R) := by
  intro h
  exact Tests.Hodge.DimensionAnchor.ratAnchor_blocks_inflation
    (R.assignment.data (Tests.Hodge.StatementIsVacuous.specVariety)) 1 (h.2 _ 1 (by decide))

/-! ### The repaired quantified statement -/

/-- **The repaired global statement.**  Same conclusion, restricted premise. -/
def ClayHodgeRepaired : Prop :=
  ∀ (R : HodgeTheoryRealization.{0, 0, 0}), IsRepaired R → R.ClayStatement

/-- The repair **preserves** the forward implication: anything proving `ClayHodge` proves the repaired
version, because `IsRepaired` refines `IsCanonical`. -/
theorem clayHodge_implies_repaired (h : ClayHodge.{0, 0, 0}) : ClayHodgeRepaired :=
  fun R hR => h R (repaired_is_canonical R hR)

/-- Per-degree form, via the constraint ledger's bridge. -/
theorem repaired_iff_hodge_class_le :
    ClayHodgeRepaired ↔
      ∀ (R : HodgeTheoryRealization), IsRepaired R →
        ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
          (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p := by
  constructor
  · intro h R hR
    exact (Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le R).mp (h R hR)
  · intro h R hR
    exact (Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le R).mpr (h R hR)

/-! ### What the repair notably does NOT do

`ClayOverstrength` derives the full-span demand by inflating a canonical realization and reading the
containment there.  `not_repaired_all_inflations` blocks that exact step, since the inflated package is
never repaired.  That is the concrete sense in which the repair removes the over-strength -- not a
claim that the repaired statement has the right content everywhere.

And the vacuity obligation is not removed: if no realization were repaired, the repaired statement
would be vacuously true, exactly as before. -/

/-- **The escape is blocked.**  Inflation was the move that turned the Clay containment into a
full-span demand; it now produces a package outside the quantifier's range. -/
theorem inflation_escape_blocked (R : HodgeTheoryRealization.{0, 0, 0})
    (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper
      ((Tests.Hodge.ClayOverstrength.inflateRealization R).assignment.data X) p :=
  not_repaired_inflation R X p

/-- **The vacuity risk, stated.**  The repair adds one more thing that must be witnessed; it does not
close the inhabitance question. -/
theorem repaired_vacuous_if_empty
    (h : ∀ R : HodgeTheoryRealization.{0, 0, 0}, ¬ IsRepaired R) : ClayHodgeRepaired :=
  fun R hR => absurd hR (h R)

end Tests.Hodge.RepairedQuantifier