module

public import Vendored.Hodge.ConiveauTrivial

/-!
# Structure of the coniveau predicates

Two monotonicity theorems, proved.  They are what makes the generalized statement's instances nested
rather than a bag of unrelated predicates.

The Hodge side needs a sup-comparison (the family for the larger coniveau is a subfamily of the one for
the smaller); the geometric side reuses the witness `Z` verbatim and only re-checks the dimension
inequality.

## What is deliberately NOT here

The bridge from `HasHodgeConiveau X (2p) p H` to the textbook wording `complexify H ≤ H^{p,p}` — at
`(2p, p)` the two side conditions `p ≤ q` and `p ≤ 2p - q` force `q = p`, so the defining sup has a
single nonempty summand and the implication ought to be immediate.  It is not: the `BettiC` index is an
integer and `hodgeComponent X (2 * p) ...` elaborates the degree as `2 * ↑p : ℤ`, while a summand
written with the same `2 * p` in a different position elaborates it as `↑(2 * p) : ℤ`.  Those are
equal as integers but not syntactically, and every rewrite I tried either failed to match or produced a
goal "not type-correct under the `instances` transparency level".  Six attempts, all recorded in the
commit history, none closed.  Rather than dress it up, it is left as
`hodgeConiveau_to_component_obligation` below.

**Not proved, not claimed:** `OrdinaryHodgeConjecture`; the above obligation; the coniveau-zero case
(see `ConiveauTrivial`).
-/

/-! Expose the declarations: without this a module file still compiles but exports nothing (olean
measured at 1648 bytes, every name unknown to importers). -/
@[expose] public section

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### Monotonicity in the coniveau -/

/-- The Hodge-coniveau condition is antitone in the coniveau. -/
theorem hasHodgeConiveau_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c c' : ℕ}
    (hcc : c' ≤ c) {H : Submodule ℚ (BettiQ X.topCat k)} (h : HasHodgeConiveau X k c H) :
    HasHodgeConiveau X k c' H := by
  have hle :
      (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) ≤
      (⨆ (p : Fin (k + 1)) (_ : c' ≤ p.1 ∧ c' ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) := by
    refine iSup_le fun p => iSup_le fun hp => ?_
    exact le_iSup_of_le p (le_iSup_of_le ⟨le_trans hcc hp.1, le_trans hcc hp.2⟩ le_rfl)
  have htop :
      (⨆ (p : Fin (k + 1)) (_ : c' ≤ p.1 ∧ c' ≤ k - p.1),
        complexify H ⊓ hodgeComponent X k p.1 (k - p.1)) ≤ complexify H := by
    refine iSup_le fun p => iSup_le fun _ => inf_le_left
  show complexify H = _
  -- `rw [h]` here would also rewrite the `complexify H` occurrences INSIDE the sup on the right,
  -- producing `(⨆ ...) ⊓ hodgeComponent ...` and a type mismatch.  Transport hle instead.
  have h1 : complexify H ≤ _ := h.symm ▸ hle
  exact le_antisymm h1 htop

/-- The geometric-coniveau condition is antitone in the coniveau: the same `Z` still works. -/
theorem hasGeometricConiveau_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c c' : ℕ}
    (hcc : c' ≤ c) {H : Submodule ℚ (BettiQ X.topCat k)} (h : HasGeometricConiveau X k c H) :
    HasGeometricConiveau X k c' H := by
  obtain ⟨Z, hZ, hsub, hdim, hker⟩ := h
  refine ⟨Z, hZ, hsub, ?_, hker⟩
  have hcast : ((c' : ℕ) : WithBot ℕ∞) ≤ ((c : ℕ) : WithBot ℕ∞) := by exact_mod_cast hcc
  calc zariskiDim Z + ((c' : ℕ) : WithBot ℕ∞) ≤ zariskiDim Z + ((c : ℕ) : WithBot ℕ∞) := by gcongr
    _ ≤ (d : WithBot ℕ∞) := hdim

/-! ### The obligation at `(2p, p)` -/

/-- **The bridge to the textbook wording, stated as an obligation rather than proved.**

At `k = 2p`, `c = p` the defining family has exactly one nonempty member (`q = p`), so
`HasHodgeConiveau X (2p) p H` should be equivalent to `complexify H ≤ H^{p,p}`.  It is not proved here
because the integer coercion of the degree does not elaborate identically in the two positions; see the
module docstring. -/
def hodgeConiveau_to_component_obligation : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat (2 * p))),
    HasHodgeConiveau X (2 * p) p H → complexify H ≤ hodgeComponent X (2 * p) p p

/-- The structural fact that the obligation rests on, proved: the side conditions pin `q` to `p`. -/
theorem coniveau_two_mul_index_forced {p : ℕ} (q : Fin (2 * p + 1))
    (h1 : p ≤ q.1) (h2 : p ≤ 2 * p - q.1) : q.1 = p := by
  omega

end HodgeStatement
