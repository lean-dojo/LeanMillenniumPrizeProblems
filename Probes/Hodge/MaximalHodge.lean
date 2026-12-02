import Problems.Hodge.Millennium

/-!
# Probe: inflating the Hodge summands -- is the repair still too weak?

Keep the cycle-class map from a canonical realization but replace *every* in-degree Hodge summand by
`⊤`.  The data stays coherent (`HodgeDataCoherence` only forces off-degree summands to be `⊥`) and
the cycle classes stay of type `(p,p)` vacuously.

If this variant is canonical then `ClayHodge` at it demands that every even-degree rational
cohomology class be a rational combination of cycle classes.  That is strictly stronger than the
Hodge conjecture, which concerns only classes of type `(p,p)`.  So this file tests whether the
current `IsCanonical` still leaves `hodge_subspace` free.
-/

open MillenniumHodge

namespace Probe.MaximalHodge

open VarietyDefinition

universe u1 u2 u3

/-- Same cohomology and cycle classes, but every in-degree Hodge summand is `⊤`. -/
noncomputable def maximalHodge {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeData.{u1, u2, u3} X :=
  { d with
    hodge_subspace := fun n p q => if p + q = n then ⊤ else ⊥
    cycle_class_is_pp := by
      intro p Z
      show d.extension_of_scalars_qc (2 * p) (d.cycle_class p Z) ∈
        (if p + p = 2 * p then ⊤ else ⊥)
      rw [if_pos (two_mul p).symm]
      exact Submodule.mem_top }

theorem maximalHodge_coherent {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeDataCoherence (maximalHodge d) := by
  constructor
  · intro n p q h
    show (if p + q = n then ⊤ else ⊥) = ⊥
    rw [if_neg h]
  · intro p
    apply le_antisymm
    · exact (maximalHodge d).hodge_class_le_hodge_class_filtration p
    · intro x _
      rw [HodgeData.mem_hodge_class_iff_complexified]
      show (maximalHodge d).extension_of_scalars_qc (2 * p) x ∈
        (if p + p = 2 * p then ⊤ else ⊥)
      rw [if_pos (two_mul p).symm]
      exact Submodule.mem_top

/-- The inflated realization: same cycles and same cycle classes, Hodge summands all of top degree. -/
noncomputable def maximalHodgeRealization (R : HodgeTheoryRealization.{u1, u2, u3}) :
    HodgeTheoryRealization.{u1, u2, u3} where
  assignment :=
    { data := fun X => maximalHodge (R.assignment.data X)
      coherent := fun X => maximalHodge_coherent _ }
  extension_injective := fun X n => R.extension_injective X n
  hodge_decomposition_spans := fun _ n => by
    rw [eq_top_iff]
    intro x _
    refine Submodule.mem_iSup_of_mem n ?_
    refine Submodule.mem_iSup_of_mem 0 ?_
    refine Submodule.mem_iSup_of_mem (Nat.add_zero n) ?_
    show x ∈ (if 0 + n = n then ⊤ else ⊥ : Submodule ℂ _)
    rw [if_pos (Nat.zero_add n)]
    exact Submodule.mem_top

end Probe.MaximalHodge
