module

public import Vendored.Hodge.ConiveauLattice

/-!
# The Hodge components sit inside the filtration steps, and the top coniveau is pure

Three facts about `hodgeComponent`, all proved, no `sorry`.

* `hodgeComponent_le_filtration`: `H^{p,q} ⊆ F^p`, because `H^{p,q}` is defined as `F^p ⊓ conj F^q`.
* `hodgeComponent_le_conj_filtration`: `H^{p,q} ⊆ \\overline{F^q}`, the other half of the definition.
* `hasHodgeConiveau_max_degree`: at `c = k` the defining family has exactly one nonempty index `p = k`,
  so **coniveau `k` forces the subspace to be purely of type `(k, 0)`**.  This is the extreme case of
  the same index-forcing used at `(2p, p)`, and it is the statement that a Hodge structure of maximal
  coniveau is "as pure as it can be".

The first two are the kind of trivial-but-load-bearing statements that a formalization must have
recorded, because every later argument about Hodge components goes through them.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- `H^{p,q}` is contained in the `p`-th filtration step. -/
theorem hodgeComponent_le_filtration {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    hodgeComponent X k p q ≤ hodgeFiltration X k p :=
  inf_le_left

/-- `H^{p,q}` is contained in the conjugate of the `q`-th filtration step. -/
theorem hodgeComponent_le_conj_filtration {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    hodgeComponent X k p q ≤ conjSubmodule (hodgeFiltration X k q) :=
  inf_le_right

/-- At the maximum coniveau `c = k` the side conditions `k ≤ p` and `k ≤ k - p` force `p = k`. -/
theorem max_coniveau_index_forced {k : ℕ} (p : Fin (k + 1))
    (_h1 : k ≤ p.1) (_h2 : k ≤ k - p.1) : p.1 = k := by
  omega

/-- **Maximal coniveau means pure of type `(k, 0)`.**  When `c = k` the only nonempty summand of the
defining sup is `p = k, q = 0`, so Hodge coniveau `k` forces `H_ℂ ⊆ H^{k,0}`. -/
theorem hasHodgeConiveau_max_degree {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k k H) :
    complexify H ≤ hodgeComponent X k k 0 := by
  have hsup : complexify H =
      (⨆ (p : Fin (k + 1)) (_ : k ≤ p.1 ∧ k ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) := h
  rw [hsup]
  refine iSup₂_le fun p hp => ?_
  obtain ⟨h1, h2⟩ := hp
  have hpk : p.1 = k := max_coniveau_index_forced p h1 h2
  have hgoal : complexify H ⊓ hodgeComponent X k p.1 (k - p.1) =
      complexify H ⊓ hodgeComponent X k k 0 := by
    rw [hpk, Nat.sub_self]
  rw [hgoal]
  exact inf_le_right

/-- The zero subspace complexifies to the zero subspace.  Verified independently by the ProofMesh
cluster as task `hodge_complexify_bot2` (node root_c7c550141f824b74887289198640f51a). -/
theorem complexify_bot {N d k : ℕ} (X : SmoothProjectiveVariety N d) :
    complexify (X := X.topCat) (k := (k : ℤ)) (⊥ : Submodule ℚ (BettiQ X.topCat k)) = ⊥ := by
  unfold complexify
  simp

end

end HodgeStatement
