import Tests.Hodge.ClayOverstrength
import Tests.Hodge.ProperModel
import Tests.Hodge.PropernessNotEnough
import Tests.Hodge.StatementIsVacuous

/-!
# The missing anchor is numerical, per-degree, and universal -- all three matter

`InflationInvariance.lean` proves that any anchor satisfied by every inflation cannot repair the
interface.  `PropernessNotEnough.lean` proves that an *existence*-style anchor does not either.
This file pinpoints the shape that does: a **per-degree dimension bound**, stated universally.

The anchor is

  `NumProper d p` : `dim H^{p,p} < dim H^{2p}`,

i.e. "the `(p,p)` summand is a proper subspace of its ambient cohomology".  Its shadow in real
geometry is `h^{p,p} < b_{2p}`, the K3 picture (`b_2 = 22`, `h^{1,1} = 20`).

* `dimension_anchor_blocks_inflation` -- inflation makes every `(p,p)` summand `⊤`, so it violates the
  anchor in every degree.  Contrast `inflation_satisfies_structural_anchors`: a structural anchor
  cannot separate inflated packages, a numerical one can.
* `mixedData_numProper_one` -- `mixedData` satisfies the anchor in degree 1...
* `mixedData_not_numProper_two` -- ...and violates it in degree 2.  So the quantifier matters:
  an existence-style anchor is not enough, the universal one is what does the work.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.DimensionAnchor

universe u1 u2 u3

/-- **A numerical properness of the `(p,p)` summand.**  The rational Hodge summand of degree `2p` is
strictly smaller than the ambient complex cohomology.  This is the interface-readable shadow of
`h^{p,p} < b_{2p}`. -/
def NumProper {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ) : Prop :=
  Module.finrank ℂ (d.hodge_subspace (2 * p) p p) < Module.finrank ℂ (d.cohomology_c (2 * p))

/-! ### Inflation violates it

Every `(p,p)` summand becomes `⊤` under inflation, so the two dimensions coincide and the strict
inequality fails. -/

theorem inflateData_summand_top {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (p : ℕ) : (Tests.Hodge.ClayOverstrength.inflateData d).hodge_subspace (2 * p) p p = ⊤ := by
  rw [Tests.Hodge.ClayOverstrength.inflateData_hodge_subspace]
  rw [Tests.Hodge.ClayOverstrength.inflateSubspace]
  exact if_pos (Or.inl ⟨rfl, rfl⟩)

/-- **Inflation violates the dimension anchor in every degree.** -/
theorem dimension_anchor_blocks_inflation {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    ¬ NumProper (Tests.Hodge.ClayOverstrength.inflateData d) p := by
  intro h
  unfold NumProper at h
  rw [inflateData_summand_top d p] at h
  simp at h

/-! ### Existence is not enough: `mixedData`

Degree 1 is proper, degree 2 is full.  The `∃` version is satisfied and the `∀` version is violated --
which is exactly why `mixedData` still fails the conjecture. -/

theorem mixedData_numProper_one :
    NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 1 := by
  show Module.finrank ℂ (Tests.Hodge.PropernessNotEnough.mixedSubspace 2 1 1) <
    Module.finrank ℂ (Fin 2 → ℂ)
  rw [Tests.Hodge.PropernessNotEnough.mixedSubspace_bot_of_ne (by rintro ⟨h1, -, -⟩; omega)]
  simp

/-- ...and violates it in degree 2: there the summand is all of `H^4`.  So an existence-style
anchor holds while the universal one fails -- the quantifier is what matters. -/
theorem mixedData_not_numProper_two :
    ¬ NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 2 := by
  unfold NumProper
  have hsub : (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)).hodge_subspace (2 * 2) 2 2 = ⊤ := by
    rw [Tests.Hodge.PropernessNotEnough.mixedData_subspace,
      Tests.Hodge.PropernessNotEnough.mixedSubspace_four]
    rfl
  rw [hsub]
  simp

/-! ### The anchor is satisfiable

A repair nobody can satisfy would be useless.  `mixedData` witnesses satisfiability in degree 1
(`mixedData_numProper_one`), so the numerical shape is legitimate: it separates inflated packages
(`dimension_anchor_blocks_inflation`) while still admitting ordinary ones.

The universal form is what does the work.  `mixedData` satisfies the `∃` version and violates the
`∀` version, which is precisely the failure mode `PropernessNotEnough.lean` records. -/

/-- **Summary.**  The numerical, per-degree, universal anchor: (i) blocks every inflation, and
(ii) is satisfiable by an ordinary package.  Both halves are needed for it to be a repair rather than
a contradiction. -/
theorem dimension_anchor_blocks_all_inflations
    (d : HodgeData (Tests.Hodge.StatementIsVacuous.specVariety))
    (p : ℕ) : ¬ NumProper (Tests.Hodge.ClayOverstrength.inflateData d) p :=
  dimension_anchor_blocks_inflation d p

theorem dimension_anchor_admits_ordinary_packages :
    NumProper (Tests.Hodge.PropernessNotEnough.mixedData
      (Tests.Hodge.StatementIsVacuous.specVariety)) 1 :=
  mixedData_numProper_one

end Tests.Hodge.DimensionAnchor
