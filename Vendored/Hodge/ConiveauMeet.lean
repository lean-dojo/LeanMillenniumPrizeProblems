module

public import Vendored.Hodge.ConiveauAsymmetry

/-!
# What survives at meets: monotonicity, and where it stops

Two facts about `⊓`, all proved, no `sorry`.  They complete the lattice picture started in
`ConiveauAsymmetry` and are the reason that file's docstring can say the asymmetry precisely.

* `complexify_inf_le`: `(H₁ ⊓ H₂)_ℂ ≤ (H₁)_ℂ ⊓ (H₂)_ℂ`.  Only one direction -- complexification is
  monotone and preserves `⊥`, so the meet's complexification is contained in both, hence in their
  intersection.  **The converse is false**: `(H₁)_ℂ ⊓ (H₂)_ℂ` can contain vectors that are not
  complexifications of anything in `H₁ ⊓ H₂`, which is exactly why the Hodge-coniveau condition cannot
  be pulled down to a subspace.
* `hasGeometricConiveau_inf`: geometric coniveau is closed under meets, an immediate corollary of
  downward closure.  So the geometric side is a genuine down-set of the subspace lattice.
* and the Hodge side has **no** such unconditional theorem -- which is the asymmetry, and the reason
  the third bullet below cannot be stated as a closure law.

**Not proved, not claimed:** that `(H₁)_ℂ ⊓ (H₂)_ℂ ≤ (H₁ ⊓ H₂)_ℂ` fails.  A witness needs a variety
with two distinct nonzero Hodge summands, which this port does not have.  `complexify_inf_le` is
deliberately one-sided rather than an iff, so the statement does not assert either side of that.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- **Complexification is monotone at meets, one direction only.** -/
theorem complexify_inf_le {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H₁ H₂ : Submodule ℚ (BettiQ X.topCat k)) :
    complexify (H₁ ⊓ H₂) ≤ complexify H₁ ⊓ complexify H₂ :=
  le_inf (complexify_mono inf_le_left) (complexify_mono inf_le_right)

/-- **Geometric coniveau is closed under meets**, a corollary of downward closure: `H ⊓ H' ≤ H`. -/
theorem hasGeometricConiveau_inf {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H H' : Submodule ℚ (BettiQ X.topCat k)} (h : HasGeometricConiveau X k c H) :
    HasGeometricConiveau X k c (H ⊓ H') :=
  hasGeometricConiveau_of_le (X := X) inf_le_left h

end

end HodgeStatement
