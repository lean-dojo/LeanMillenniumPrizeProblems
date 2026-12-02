import Problems.Hodge.Millennium

/-!
# The cycle-class map is constrained by `IsCanonical`

Regression test for the second defect of the September 2026 review.  Before the repair,
rewarding `cycle_class` by the identically zero map preserved every `IsCanonical` anchor, so
`ClayHodge` forced all even-degree rational cohomology to vanish -- a statement that becomes
*false* as soon as a variety has a complex point.

The repair adds `cycle_class_nontrivial` to `HodgeTheoryRealization.IsCanonical`.  This file
asserts that the zero map is now excluded: `killCyclesRealization` is *not* canonical, so
`ClayHodge` may no longer be instantiated with it.
-/

open MillenniumHodge

namespace Tests.Hodge.CycleClassUnconstrained

open VarietyDefinition

universe u1 u2 u3

/-- Same cohomology and cycle types as `d`, but all in-degree Hodge summands are `⊤` and the
cycle-class map is identically zero. -/
noncomputable def killCycles {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeData.{u1, u2, u3} X :=
  { d with
    hodge_subspace := fun n p q => if p + q = n then ⊤ else ⊥
    cycle_class := fun _ _ => 0
    cycle_class_is_pp := by
      intro p Z
      show d.extension_of_scalars_qc (2 * p) 0 ∈ (if p + p = 2 * p then ⊤ else ⊥)
      rw [map_zero]
      exact Submodule.zero_mem _ }

variable {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)

theorem killCycles_hodge_subspace (n p q : ℕ) :
    (killCycles d).hodge_subspace n p q = if p + q = n then ⊤ else ⊥ := rfl

theorem killCycles_cycle_class (p : ℕ) : (killCycles d).cycle_class p = fun _ => 0 := rfl

theorem killCycles_extension (n : ℕ) :
    (killCycles d).extension_of_scalars_qc n = d.extension_of_scalars_qc n := rfl

theorem killCycles_hodge_class_eq_top (p : ℕ) : (killCycles d).hodge_class p = ⊤ := by
  rw [eq_top_iff]
  intro x _
  rw [HodgeData.mem_hodge_class_iff_complexified, killCycles_hodge_subspace,
    if_pos (two_mul p).symm]
  exact Submodule.mem_top

theorem killCycles_coherent : HodgeDataCoherence (killCycles d) := by
  constructor
  · intro n p q h
    rw [killCycles_hodge_subspace, if_neg h]
  · intro p
    apply le_antisymm
    · exact (killCycles d).hodge_class_le_hodge_class_filtration p
    · rw [killCycles_hodge_class_eq_top]
      exact le_top

theorem killCycles_spans (n : ℕ) :
    (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_hpq : p + q = n), (killCycles d).hodge_subspace n p q) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  refine Submodule.mem_iSup_of_mem n ?_
  refine Submodule.mem_iSup_of_mem 0 ?_
  refine Submodule.mem_iSup_of_mem (Nat.add_zero n) ?_
  rw [killCycles_hodge_subspace, if_pos (Nat.add_zero n)]
  exact Submodule.mem_top

/-- The modified realization: same cohomology, no cycle classes. -/
noncomputable def killCyclesRealization (R : HodgeTheoryRealization.{u1, u2, u3}) :
    HodgeTheoryRealization.{u1, u2, u3} where
  assignment :=
    { data := fun X => killCycles (R.assignment.data X)
      coherent := fun _ => killCycles_coherent _ }
  extension_injective := fun X n => R.extension_injective X n
  hodge_decomposition_spans := fun _ n => killCycles_spans _ n

/-- Killing the cycle classes still preserves the cohomological and geometric anchors.  Those
anchors alone did not constrain `cycle_class` before the repair. -/
theorem killCyclesRealization_anchors (R : HodgeTheoryRealization.{u1, u2, u3})
    (h : R.IsCanonical) :
    (∀ (X : SmoothProjectiveVariety ℂ) (n : ℕ),
      Nonempty (((killCyclesRealization R).assignment.data X).cohomology_q n ≃ₗ[ℚ]
        bettiCohomology ℚ X n)) ∧
    (∀ (X : SmoothProjectiveVariety ℂ) (n : ℕ),
      Nonempty (((killCyclesRealization R).assignment.data X).cohomology_c n ≃ₗ[ℂ]
        bettiCohomology ℂ X n)) :=
  ⟨h.rational_cohomology_is_betti, h.complex_cohomology_is_betti⟩

/-- `killCyclesRealization` is *not* canonical: the repaired interface requires a nonzero
cycle class, and its cycle-class map is identically zero. -/
theorem killCyclesRealization_not_isCanonical (R : HodgeTheoryRealization.{u1, u2, u3}) :
    ¬ (killCyclesRealization R).IsCanonical := by
  intro hcan
  obtain ⟨X, p, Z, hZ⟩ := hcan.cycle_class_nontrivial
  exact hZ rfl

end Tests.Hodge.CycleClassUnconstrained
