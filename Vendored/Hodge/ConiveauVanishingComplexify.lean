module

public import Vendored.Hodge.ConiveauTextbook
public import Vendored.Hodge.VacuityAudit

/-!
# Any subspace whose complexification vanishes has Hodge coniveau for *every* coniveau

`hasHodgeConiveau_of_complexify_eq_bot`: if `complexify H = ⊥` then `HasHodgeConiveau X k c H` holds for
**all** `c`, with no other hypothesis.  The reason is one line: every summand
`complexify H ⊓ H^{p,k-p}` is then `⊥ ⊓ _ = ⊥`, so the defining sup is `⊥`, which is exactly what the
equation demands.

## Why this is worth stating

`ConiveauTrivial` proved the same conclusion for `H = ⊥` alone.  This generalises it to *any* subspace
whose complexification vanishes — which, when rational cohomology is trivial in that degree, is **every**
subspace.  So this is the structural version of the vacuity audit:

* if `BettiQ X k` is a subsingleton then *all* subspaces satisfy the hypothesis at *every* coniveau, so
  the conjecture reduces (for that `X`, `k`) to a statement about `⊥` alone;
* the hypothesis therefore does not merely "become easy" at one coniveau — it is inherited by any
  class whose complexification is zero, for all `c` simultaneously.

That makes the `bettiQ_nontrivial_obligation` sharper than a single point of failure: the whole
hypothesis of the generalized statement is spanned by complexification being nonzero.

## What is NOT claimed

That `complexify H = ⊥` has *any* nonzero instance.  If `BettiQ` is nontrivial, `complexify` of a nonzero
line can still be zero only if `bettiToComplex` is not injective — and injectivity is exactly the
absent obligation from `ConiveauAsymmetry`.  So this theorem and that obligation are about the same
fault line, seen from opposite sides: one says what happens if the map is lossy, the other is the
statement that it is not.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- **Vanishing complexification buys every coniveau.**  If `complexify H = ⊥` then
`HasHodgeConiveau X k c H` for every `c`. -/
theorem hasHodgeConiveau_of_complexify_eq_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) {k : ℕ}
    {H : Submodule ℚ (BettiQ X.topCat k)} (hbot : complexify H = ⊥) (c : ℕ) :
    HasHodgeConiveau X k c H := by
  unfold HasHodgeConiveau
  rw [hbot]
  -- every summand is `⊥ ⊓ _ = ⊥`, so the sup is `⊥`, matching the left side.
  simp

/-- The contrapositive, stated because it is the form that says where the content lives: if some
coniveau fails for `H`, then `complexify H ≠ ⊥`. -/
theorem complexify_ne_bot_of_not_hasHodgeConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H : Submodule ℚ (BettiQ X.topCat k)} (h : ¬ HasHodgeConiveau X k c H) :
    complexify H ≠ ⊥ :=
  fun hbot => h (hasHodgeConiveau_of_complexify_eq_bot X hbot c)

end

end HodgeStatement
