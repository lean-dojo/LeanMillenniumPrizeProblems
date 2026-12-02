import Problems.Hodge.Millennium

/-!
# The inflated-summand attack is blocked, machine-checked

Before the third repair, keeping a canonical realization's cycle-class map but replacing every
in-degree Hodge summand by `⊤` still satisfied every `IsCanonical` anchor.  `ClayHodge` instantiated
at that data then demanded that *every* even-degree rational class be a combination of cycle
classes -- strictly stronger than the Hodge conjecture.

This file proves the obstruction rather than only asserting it: the new field
`hodge_summands_disjoint` forces two distinct summands of degree `2` to meet in `⊥`, whereas
inflation makes them both `⊤`, whose intersection is `⊤`.  Together these are contradictory.
-/

open MillenniumHodge

namespace Tests.Hodge.MaximalHodgeBlocked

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

/-- The inflated data stays coherent: off-degree summands remain `⊥`. -/
theorem maximalHodge_coherent {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeDataCoherence (maximalHodge d) := by
  constructor
  · intro n p q h
    show (if p + q = n then ⊤ else ⊥) = ⊥
    rw [if_neg h]
    rfl
  · intro p
    apply le_antisymm
    · exact (maximalHodge d).hodge_class_le_hodge_class_filtration p
    · intro x _
      rw [HodgeData.mem_hodge_class_iff_complexified]
      show (maximalHodge d).extension_of_scalars_qc (2 * p) x ∈
        (if p + p = 2 * p then ⊤ else ⊥)
      rw [if_pos (two_mul p).symm]
      exact Submodule.mem_top

/-- In degree `2` the two distinct summands `H^{1,1}` and `H^{0,2}` are both `⊤} after inflation,
so their intersection is the whole of `H^2`. -/
theorem maximalHodge_summands_meet_in_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) :
    (maximalHodge d).hodge_subspace 2 1 1 ⊓ (maximalHodge d).hodge_subspace 2 0 2 = ⊤ := by
  show (if 1 + 1 = 2 then ⊤ else ⊥ : Submodule ℂ (d.cohomology_c 2)) ⊓
      (if 0 + 2 = 2 then ⊤ else ⊥ : Submodule ℂ (d.cohomology_c 2)) = ⊤
  simp

/-- **The obstruction, in the form the interface actually states it.**

`hodge_summands_disjoint` requires every two distinct summands of one degree to meet in `⊥`.  The
inflated data makes two of them meet in `⊤`, so the two obligations cannot both hold unless the
cohomology group is trivial.  This theorem packages that conflict. -/
theorem disjointness_blocks_inflation {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) [Nontrivial (d.cohomology_c 2)] :
    ¬ (∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
        (maximalHodge d).hodge_subspace n p q ⊓ (maximalHodge d).hodge_subspace n p' q' = ⊥) := by
  intro hdis
  have htop := maximalHodge_summands_meet_in_top d
  have hbot := hdis 2 1 1 0 2 (by norm_num) (by norm_num) (by decide)
  rw [htop] at hbot
  -- `⊤ = ⊥` is impossible in a nontrivial module.
  haveI : Nontrivial (d.cohomology_c 2) := inferInstance
  exact absurd hbot (top_ne_bot (α := Submodule ℂ (d.cohomology_c 2)))

end Tests.Hodge.MaximalHodgeBlocked
