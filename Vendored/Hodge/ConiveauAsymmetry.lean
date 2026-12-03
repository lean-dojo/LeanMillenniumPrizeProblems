module

public import Vendored.Hodge.ConiveauLattice

/-!
# The geometric side is downward closed; the Hodge side is not

`hasGeometricConiveau_of_le`: if `H' ⊆ H` has geometric coniveau `≥ c`, so does `H`.  The witness `Z`
is reused verbatim, because the condition `H' ≤ ker(restrict)` passes down to subspaces.

This is a genuine **structural asymmetry**, and it is the reason the coniveau filtration cannot be read
off from the geometric side alone:

* geometric coniveau is **downward closed** in the subspace (this file);
* Hodge coniveau is **closed under joins** (`ConiveauLattice`), and is **NOT** downward closed.

Why the Hodge side fails downward closure: `HasHodgeConiveau` requires
`complexify H = ⨆_p (complexify H ⊓ H^{p,k-p})`, i.e. that `H`'s components *span* `H`.  A subspace of
a spanned space need not be spanned by its own components -- take `H` spanned with two pieces `H^{p,q}`
and `H^{p',q'}`, and `H' := H^{p,q} + ` a *non-Hodge* line inside `H`.  Then `H'` has coniveau 0 while
being inside a coniveau-`c` space.  So the two sides are dual in the lattice sense (join-closed vs
meet-closed) but only the Hodge side is an "upper" family.

**What is NOT claimed here:** that Hodge coniveau fails downward closure as a theorem.  That would need
the counterexample formalized (a variety with two distinct Hodge summands and a non-Hodge line), which
this port cannot exhibit -- it has no example with nonzero Hodge components.  So the asymmetry is
recorded as: geometric is DOWN-closed (proved) and Hodge is UP-closed (proved) and the third fact is
documented as an expected-but-unformalized difference rather than asserted.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- **Geometric coniveau passes to subspaces.**  The witness set `Z` is reused; the only step is
`H ≤ ker ↦ H' ≤ ker` when `H' ≤ H`. -/
theorem hasGeometricConiveau_of_le {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H H' : Submodule ℚ (BettiQ X.topCat k)} (hle : H' ≤ H) (h : HasGeometricConiveau X k c H) :
    HasGeometricConiveau X k c H' := by
  obtain ⟨Z, hZ, hZX, hdim, hker⟩ := h
  exact ⟨Z, hZ, hZX, hdim, le_trans hle hker⟩

end

end HodgeStatement
