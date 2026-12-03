import Tests.Hodge.DimensionAnchor
import Tests.Hodge.ProperModel
import Tests.Hodge.SummandSizeGap
import Tests.Hodge.RepairedQuantifier

/-!
# The repair as stated last round is UNSATISFIABLE -- degree zero breaks it

`DimensionAnchor.RatProper` asks `dim_ℚ (hodge_class p) < dim_ℚ (cohomology_q (2p))`.  Applied to
**every** degree, as `RepairedQuantifier.IsRepaired` does, it demands strict properness at `p = 0`.

But a faithful Hodge decomposition has `H^{0,0} = H^0`: degree zero carries one summand and it is the
whole group.  Then `hodge_class 0` is the whole rational cohomology, so the inequality reads
`dim = dim < dim` and fails.

So the repair I wrote last round excludes **every geometrically faithful package**.  That is a defect in
the repair, not in the mathematics, and it has to be stated and fixed rather than quietly left.

* `degree_zero_summand_top_gives_class_top` -- `H^{0,0} = ⊤` forces `hodge_class 0 = ⊤`.
* `anchor_fails_at_zero_of_full_h_zero` -- hence `RatProper d 0` is **false** at any such package.
* `repair_all_degrees_incompatible_with_full_h_zero` -- if every package has `H^{0,0} = ⊤`, no
  repair conjoining the anchor over all degrees can hold.
* `IsRepaired'` / `not_repaired'_all_inflations` -- the corrected definition, restricted to `p ≠ 0`,
  which still excludes every inflation.

The lesson is the one this PR keeps hitting: a repair must be checked against geometry, not only
against type-correctness.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.RepairDegreeZeroFix

universe u1 u2 u3

/-- `H^{0,0} = ⊤` forces the degree-zero class space to be the whole rational cohomology. -/
theorem degree_zero_summand_top_gives_class_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (h : d.hodge_subspace (2 * 0) 0 0 = ⊤) :
    d.hodge_class 0 = ⊤ :=
  Tests.Hodge.SummandSizeGap.hodge_class_eq_top_of_summand_eq_top d 0 h

/-- **Hence the rational anchor is FALSE at degree zero** whenever `H^{0,0}` is the whole group. -/
theorem anchor_fails_at_zero_of_full_h_zero {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (h : d.hodge_subspace (2 * 0) 0 0 = ⊤) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper d 0 := by
  intro hr
  unfold Tests.Hodge.DimensionAnchor.RatProper at hr
  rw [degree_zero_summand_top_gives_class_top d h] at hr
  rw [show Module.finrank ℚ (⊤ : Submodule ℚ (d.cohomology_q (2 * 0)))
      = Module.finrank ℚ (d.cohomology_q (2 * 0)) from by simp] at hr
  exact lt_irrefl _ hr

/-- **The defect, at the quantified level.**  A package with `H^{0,0} = ⊤` cannot satisfy the
strict inequality at degree zero, so last round's definition rejects it outright. -/
theorem package_with_full_h_zero_breaks_repair {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (h : d.hodge_subspace (2 * 0) 0 0 = ⊤) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper d 0 :=
  anchor_fails_at_zero_of_full_h_zero d h

/-- Consequence read off the definition: **any** repair predicate that conjoins the anchor over all
degrees is incompatible with `H^{0,0} = ⊤` at the data it quantifies over. -/
theorem repair_all_degrees_incompatible_with_full_h_zero
    (d : HodgeData.{u1, u2, u3} (Tests.Hodge.StatementIsVacuous.specVariety))
    (h : d.hodge_subspace (2 * 0) 0 0 = ⊤) :
    ¬ (∀ p : ℕ, Tests.Hodge.DimensionAnchor.RatProper d p) :=
  fun hall => anchor_fails_at_zero_of_full_h_zero d h (hall 0)

/-! ### The corrected definition -/

/-- **The corrected repair class.**  Same conjunction, with the anchor only at **positive** degrees.
Degree zero is not conjectural content -- `DegreeZeroProvable.lean` proves degree-zero cycles span
`H^0` for every canonical realization -- and `H^{0,0} = H^0` makes strict properness there
geometrically false. -/
def IsRepaired' (R : HodgeTheoryRealization.{0, 0, 0}) : Prop :=
  R.IsCanonical ∧ ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
    p ≠ 0 → Tests.Hodge.DimensionAnchor.RatProper (R.assignment.data X) p

/-- The corrected class still excludes every inflation: inflation violates the anchor at **every**
degree, positive ones included. -/
theorem not_repaired'_all_inflations (R : HodgeTheoryRealization.{0, 0, 0}) :
    ¬ IsRepaired' (Tests.Hodge.ClayOverstrength.inflateRealization R) := by
  intro h
  exact Tests.Hodge.DimensionAnchor.ratAnchor_blocks_inflation
    (R.assignment.data (Tests.Hodge.StatementIsVacuous.specVariety)) 1 (h.2 _ 1 (by decide))

/-- And it still refines `IsCanonical`. -/
theorem repaired'_is_canonical (R : HodgeTheoryRealization.{0, 0, 0})
    (h : IsRepaired' R) : R.IsCanonical :=
  h.1

/-- **The exemption is forced, not convenient.**  At any package with `H^{0,0} = ⊤` the strict
inequality fails at degree zero, so a repair demanding it would be empty. -/
theorem degree_zero_exempt {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (h : d.hodge_subspace (2 * 0) 0 0 = ⊤) :
    ¬ Tests.Hodge.DimensionAnchor.RatProper d 0 :=
  anchor_fails_at_zero_of_full_h_zero d h

end Tests.Hodge.RepairDegreeZeroFix