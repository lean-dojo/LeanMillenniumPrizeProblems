module

public import Vendored.Hodge.ConiveauMono

/-!
# The Hodge-coniveau condition at `(2p, p)` in textbook form

At degree `2 * p` and coniveau `p`, the two side conditions `p ≤ q` and `p ≤ 2p - q` force `q = p`
(`coniveau_two_mul_index_forced`), so the sup defining `HasHodgeConiveau` has exactly one nonempty
summand and the hypothesis says precisely `complexify H ≤ H^{p,p}` — the textbook condition on a Hodge
class.  Both directions are proved here.

## How this was finally closed

`Statement.lean` already builds the `c = p` instance by hand (its `hconiv` step, using `le_iSup₂_of_le`),
so the forward direction was never the hard part.  The backward direction is the one where every
rewrite-based attempt timed out at `isDefEq` with millions of heartbeats, because rewriting a
dependent `⨆` over `Fin (2 * p + 1)` forces Lean to unfold the whole telescope.  Proving `iSup₂_le`
directly, term by term, avoids that: the summand comparison is a plain congruence of
`hodgeComponent` in its two `ℕ` parameters, so no sup is ever unfolded.

## The other trap, recorded

The summand comparison must simplify `2 * p - p` (not `2 * p - ↑q`): after `rw [q.1 = p]` the
occurrences of `q` in the goal are already `p`, so the subtraction fact has to be stated in terms of
`p` or the rewrite misses.  That was one of the six failed attempts.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- If `complexify H` is contained in `H^{p,p}` then `H` has Hodge coniveau `≥ p` in degree
`2p`: the single summand at `q = p` already spans it. -/
theorem hasHodgeConiveau_two_mul_of_le_component {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat ((2 * p : ℕ) : ℤ)))
    (h : complexify H ≤ hodgeComponent X (2 * p) p p) : HasHodgeConiveau X (2 * p) p H := by
  unfold HasHodgeConiveau
  apply le_antisymm
  · -- the `q = p` summand is `complexify H ⊓ H^{p,p} = complexify H`
    let i : Fin (2 * p + 1) := ⟨p, by omega⟩
    have hi : p ≤ i.1 ∧ p ≤ 2 * p - i.1 := by
      dsimp [i]
      omega
    refine le_trans ?_ (le_iSup₂_of_le i hi le_rfl)
    have hsub : 2 * p - i.1 = p := by
      dsimp [i]
      omega
    rw [hsub]
    exact le_inf le_rfl h
  · exact iSup₂_le fun _ _ => inf_le_left

/-- Conversely, Hodge coniveau `≥ p` in degree `2p` forces `complexify H ≤ H^{p,p}`: every nonempty
summand of the defining sup is that one, and it is contained in `H^{p,p}`. -/
theorem hasHodgeConiveau_two_mul_le_component {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat ((2 * p : ℕ) : ℤ)))
    (h : HasHodgeConiveau X (2 * p) p H) :
    complexify H ≤ hodgeComponent X (2 * p) p p := by
  -- `h` is the equation `complexify H = ⨆ ...`; transport it so the goal becomes a sup bound,
  -- and bound the sup term by term (no unfolding of the telescope).
  have hsup : complexify H = (⨆ (q : Fin (2 * p + 1)) (_ : p ≤ q.1 ∧ p ≤ 2 * p - q.1),
      complexify H ⊓ hodgeComponent X (2 * p) q.1 (2 * p - q.1)) := h
  rw [hsup]
  refine iSup₂_le fun q hq => ?_
  obtain ⟨h1, h2⟩ := hq
  -- Rewrite the summand to the `p` form: after `q.1 = p` the subtraction is `2 * p - p`.
  have hq1 : q.1 = p := coniveau_two_mul_index_forced q h1 h2
  have hq2 : 2 * p - p = p := by omega
  rw [hq1, hq2]
  exact inf_le_right

/-- The textbook form of the hypothesis at `(2p, p)`, as an iff. -/
theorem hasHodgeConiveau_two_mul_iff {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat ((2 * p : ℕ) : ℤ))) :
    HasHodgeConiveau X (2 * p) p H ↔ complexify H ≤ hodgeComponent X (2 * p) p p :=
  ⟨hasHodgeConiveau_two_mul_le_component X p H, hasHodgeConiveau_two_mul_of_le_component X p H⟩

/-!
## The `ConiveauMono` obligation, discharged

`ConiveauMono.hodgeConiveau_to_component_obligation` was recorded as open because the degree coercion
did not elaborate identically in the two positions.  It is now a theorem, and the proof is one line:
`(hasHodgeConiveau_two_mul_iff X (H := H)).mp h`.  What made it work was writing the degree as
`((2 * p : Nat) : Int)` in the obligation's statement rather than `2 * p` -- the fourth time this
coercion mismatch cost an attempt in this port, and the reason the original attempt stalled.

Kept here rather than in `ConiveauMono` because `ConiveauTextbook` imports that module, so the
witness cannot live there without a cycle.
-/

/-- **The `(2p, p)` bridge obligation holds.** -/
theorem hodgeConiveau_to_component_obligation_holds :
    hodgeConiveau_to_component_obligation := by
  intro N d X p H h
  exact (hasHodgeConiveau_two_mul_iff X (H := H)).mp h

end

end HodgeStatement
