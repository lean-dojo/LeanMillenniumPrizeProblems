module

public import Vendored.Hodge.HodgeComponentBasic
public import Vendored.Hodge.SanityChecks

/-!
# Hodge components vanish outside the geometric range

`hodgeComponent_eq_bot_of_gt`: for `p > d`, the `(p, q)` Hodge component is `⊥`, given that the
holomorphic de Rham comparison is a quasi-isomorphism (the holomorphic Poincaré lemma).

This is a real structural fact about the Hodge decomposition and it was missing: `H^{p,q}` is
`F^p ⊓ conj F^q`, so it suffices that `F^p = ⊥`, and `hodgeFiltration_eq_bot_of_gt_of_quasiIso` supplies
exactly that for `p > d`.  The corollary is that a Hodge structure in degree `k` has no components with
either index beyond the dimension of the variety — the geometric boundary on the Hodge diamond.

**The hypothesis is not decorative.**  Without the quasi-isomorphism, `F^p` is only `ker(ι_*)`
(`hodgeFiltration_eq_ker_of_gt`), not `⊥`, so the component need not vanish.  The Poincaré lemma is
standard but *not proved in this port*, so the theorem is stated conditionally rather than assumed.

Also proved: the two-index version, and the statement that the summands in `HasHodgeConiveau`'s defining
sup vanish whenever either index exceeds `d` — which is what makes the sup effectively finite-range.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- `H^{p,q} = ⊥` when `p > d`, given the holomorphic Poincaré lemma. -/
theorem hodgeComponent_eq_bot_of_gt {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p q : ℕ} (hp : d < p) [hqi : QuasiIso (constToHolDeRham X)] :
    hodgeComponent X k p q = ⊥ := by
  have hbot : hodgeFiltration X k p = ⊥ := hodgeFiltration_eq_bot_of_gt_of_quasiIso X k hp
  have : hodgeComponent X k p q ≤ (⊥ : Submodule ℂ (BettiC X.topCat (↑k))) := by
    rw [← hbot]
    exact hodgeComponent_le_filtration X k p q
  exact le_bot_iff.mp this

/-- The other index: `H^{p,q} = ⊥` when `q > d`. -/
theorem hodgeComponent_eq_bot_of_gt_right {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p q : ℕ} (hq : d < q) [hqi : QuasiIso (constToHolDeRham X)] :
    hodgeComponent X k p q = ⊥ := by
  have hbot : hodgeFiltration X k q = ⊥ := hodgeFiltration_eq_bot_of_gt_of_quasiIso X k hq
  -- `conjSubmodule` is a `map`, and `Submodule.map f ⊥ = ⊥`.
  have hconj : conjSubmodule (hodgeFiltration X k q) = (⊥ : Submodule ℂ (BettiC X.topCat (↑k))) := by
    rw [conjSubmodule, hbot, Submodule.map_bot]
  have hle : hodgeComponent X k p q ≤ (⊥ : Submodule ℂ (BettiC X.topCat (↑k))) := by
    rw [← hconj]
    exact hodgeComponent_le_conj_filtration X k p q
  exact le_bot_iff.mp hle

/-- **Every summand of the coniveau sup vanishes outside the range.**  So the sup defining Hodge
coniveau is effectively finite: only indices with both `p ≤ d` and `k - p ≤ d` can contribute,
i.e. only `k - d ≤ p ≤ d`. -/
theorem hasHodgeConiveau_summand_eq_bot_of_out_of_range {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (k : ℕ) (H : Submodule ℚ (BettiQ X.topCat k)) (p : Fin (k + 1))
    (hout : d < p.1 ∨ d < k - p.1) [hqi : QuasiIso (constToHolDeRham X)] :
    complexify H ⊓ hodgeComponent X k p.1 (k - p.1) = ⊥ := by
  rcases hout with hp | hq
  · rw [hodgeComponent_eq_bot_of_gt X k hp]
    simp
  · rw [hodgeComponent_eq_bot_of_gt_right X k hq]
    simp

end

end HodgeStatement
