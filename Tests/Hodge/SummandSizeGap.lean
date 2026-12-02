import Problems.Hodge.Millennium

/-!
# The anchor set does not bound the size of a single Hodge summand

`MaximalHodgeBlocked.lean` shows that inflating *every* in-degree summand is blocked by
`hodge_summands_disjoint`.  That anchor bounds how *many* summands of a degree may be nontrivial.
It says nothing about how *large* the one nontrivial summand may be.

This file records the consequence.  If the `(p,p)` summand happens to be the whole group,
`hodge_class p` is the whole group too (it is the preimage of `⊤` under complexification, and
`comap _ ⊤ = ⊤` unconditionally).  Then the Clay containment becomes the demand that *all*
rational degree-`2p` cohomology be spanned by cycle classes -- which is strictly stronger than
the Hodge conjecture and false whenever a transcendental class exists.

Nothing in the anchors forbids that: `HodgeDataCoherence` only sets off-degree summands to `⊥`, and
disjointness only separates summands *within* a degree.  A numerical constraint (`dim H^{p,p} =
h^{p,p}` from a genuine Hodge decomposition) would, and the interface does not have one.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.SummandSizeGap

universe u1 u2 u3

/-- If the `(p,p)` summand is the whole complex cohomology group, then the Hodge class space is
the whole rational cohomology group.  `comap _ ⊤ = ⊤` holds for every linear map, injective or
not. -/
theorem hodge_class_eq_top_of_summand_eq_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (h : d.hodge_subspace (2 * p) p p = ⊤) : d.hodge_class p = ⊤ := by
  rw [HodgeData.hodge_class, h, Submodule.restrictScalars_top, Submodule.comap_top]

/-- **The sharp obstruction.**  A realization whose `(p,p)` summand is the whole group, but whose
cycle classes do not span the whole group, fails the Clay containment in that degree. -/
theorem not_hodgeConjecture_of_inflated_summand {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (h : d.hodge_subspace (2 * p) p p = ⊤)
    (hspan : d.algebraic_cohomology p ≠ ⊤) :
    ¬ _root_.MillenniumHodge.HodgeConjecture X d := by
  intro hc
  exact hspan (top_le_iff.mp (by
    rw [← hodge_class_eq_top_of_summand_eq_top d p h]
    exact hc p))

/-- Consequently disjointness alone cannot exclude such a realization.  This is the precise form
of the residual gap: the anchor separates summands but does not bound one summand's dimension. -/
theorem disjointness_does_not_bound_summand_size {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) (h : d.hodge_subspace (2 * p) p p = ⊤)
    (hcoh : HodgeDataCoherence d) :
    ∀ q : ℕ, q ≠ p → d.hodge_subspace (2 * p) p q = ⊥ := by
  intro q hq
  exact hcoh.hodge_subspace_eq_bot_of_off_diagonal hq

end Tests.Hodge.SummandSizeGap