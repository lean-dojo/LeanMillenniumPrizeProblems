import Tests.Hodge.DimensionAnchor
import Tests.Hodge.ClayOverstrength
import Tests.Hodge.StatementIsVacuous

/-!
# What the corrected anchor does to the quantified statement

`DimensionAnchor.lean` states the rational-side per-degree bound and proves the three properties a
repair needs.  This file applies it to the **quantified** statement: `ClayHodge` ranges over canonical
realizations, so a repair has to be phrased as a restriction on that class, not on one package.

The pattern is the one `InflationInvariance.lean` established: a repair is a **conjunct** on
`IsCanonical`, never a replacement of it.  Conjoining is the only way to keep all the existing anchors
(which is what `inflateRealization_isCanonical` exploits) while excluding the inflated packages
(which is what the anchor must do).

Results:

* `repaired_is_canonical` -- the repaired class is a sub-class of canonical realizations, so anything
  proved for canonical realizations still applies.
* `not_repaired_all_inflations` -- **the point of the repair**: no inflation of any canonical
  realization is repaired, at any degree.
* `repaired_inflation_free` -- contrapositive: a repaired realization cannot be an inflation of a
  canonical one.  At the quantified level this means the repaired statement no longer quantifies over
  the over-strength packages.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.RepairedQuantifier

universe u1 u2 u3

/-- **The repaired class of realizations.**  Canonical, plus the rational-side per-degree bound in
every variety and every degree.  This is a *conjunction* on the existing class: it restricts, it does
not redefine. -/
def IsRepaired (R : HodgeTheoryRealization.{u1, u2, u3}) : Prop :=
  R.IsCanonical ∧ ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
    Tests.Hodge.DimensionAnchor.RatProper (R.assignment.data X) p

/-- The repaired class sits inside the canonical one, so repairs do not invalidate earlier results. -/
theorem repaired_is_canonical (R : HodgeTheoryRealization.{u1, u2, u3})
    (h : IsRepaired R) : R.IsCanonical :=
  h.1

/-- **Every inflation violates the repair.**  At any degree: inflation makes the Hodge class space
`⊤`, so its rational dimension equals the ambient one and the strict inequality fails. -/
theorem not_repaired_inflation {R : HodgeTheoryRealization.{u1, u2, u3}}
    (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper
      ((Tests.Hodge.ClayOverstrength.inflateRealization R).assignment.data X) p :=
  Tests.Hodge.DimensionAnchor.ratAnchor_blocks_inflation (R.assignment.data X) p

/-- **No inflation of any canonical realization is repaired.** -/
theorem not_repaired_all_inflations (R : HodgeTheoryRealization.{u1, u2, u3}) :
    ¬ IsRepaired (Tests.Hodge.ClayOverstrength.inflateRealization R) := by
  intro h
  exact Tests.Hodge.DimensionAnchor.ratAnchor_blocks_inflation
    (R.assignment.data (Tests.Hodge.StatementIsVacuous.specVariety)) 0 (h.2 _ 0)

/-- **Contrapositive form.**  A repaired realization is not the inflation of anything canonical that
already satisfies the anchor -- so the repaired statement has stopped quantifying over the
over-strength packages that made `ClayHodge` deny transcendental classes. -/
theorem repaired_inflation_free (R : HodgeTheoryRealization.{u1, u2, u3})
    (h : IsRepaired (Tests.Hodge.ClayOverstrength.inflateRealization R)) : False :=
  not_repaired_all_inflations R h

end Tests.Hodge.RepairedQuantifier