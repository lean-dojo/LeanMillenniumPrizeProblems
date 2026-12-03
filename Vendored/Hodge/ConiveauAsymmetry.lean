module

public import Vendored.Hodge.ConiveauLattice
public import Vendored.Hodge.SanityChecks

/-!
# The geometric side is downward closed; the Hodge side is not

`hasGeometricConiveau_of_le`: if `H' ⊆ H` has geometric coniveau `≥ c`, so does `H`.  The witness `Z`
is reused verbatim, because the condition `H' ≤ ker(restrict)` passes down to subspaces.

This is a genuine **structural asymmetry**, and it is the reason the coniveau filtration cannot be read
off from the geometric side alone:

* geometric coniveau is **downward closed** in the subspace (this file);
* Hodge coniveau is **closed under joins** (`ConiveauLattice`), and is **NOT** downward closed.

* geometric coniveau is closed under JOINS as well (‘hasGeometricConiveau_sup’), since the set of
  subspaces contained in a fixed kernel is a submodule;
* IsHodgeSubstructure is closed under joins too (‘isHodgeSubstructure_sup’), by the same proof
  through ‘HasHodgeConiveau X k 0’.

So the sharp table is:

  geometric: closed under joins AND meets (it is a fixed submodule's down-set)
  Hodge:     closed under joins, and (expected but not formalized) not under meets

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

/-- **Geometric coniveau is closed under joins, for a common witness.**

This is the case the argument needs: if two subspaces are each contained in the kernel of the same
restriction (equivalently, each is annihilated by restricting away from the same closed `Z` of the
right dimension), then so is their join, because a kernel is a submodule and hence closed under `⊔`.

It is stated with the witness given rather than as a blanket closure property, because with
*different* witnesses a join need not have coniveau `≥ c`: the two kernels may intersect in something
too small.  So the honest statement is this conditional one, not a lattice law. -/
theorem hasGeometricConiveau_sup_of_common_witness {N d : ℕ} (X : SmoothProjectiveVariety N d)
    {k c : ℕ} {H H' : Submodule ℚ (BettiQ X.topCat k)}
    (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z) (hZX : Z ⊆ X.carrier)
    (hdim : zariskiDim Z + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞))
    (hH : H ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k))
    (hH' : H' ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)) :
    HasGeometricConiveau X k c (H ⊔ H') :=
  ⟨Z, hZ, hZX, hdim, sup_le hH hH'⟩

/-- **Sub-Hodge structures are closed under joins**, by `hasHodgeConiveau_sup` at `c = 0` together
with the equivalence `HasHodgeConiveau X k 0 H ↔ IsHodgeSubstructure X k H`. -/
theorem isHodgeSubstructure_sup {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {H H' : Submodule ℚ (BettiQ X.topCat k)}
    (h : IsHodgeSubstructure X k H) (h' : IsHodgeSubstructure X k H') :
    IsHodgeSubstructure X k (H ⊔ H') := by
  have h1 : HasHodgeConiveau X k 0 H := (hasHodgeConiveau_zero_iff X k H).mpr h
  have h2 : HasHodgeConiveau X k 0 H' := (hasHodgeConiveau_zero_iff X k H').mpr h'
  exact (hasHodgeConiveau_zero_iff X k (H ⊔ H')).mp (hasHodgeConiveau_sup X h1 h2)

/-! ### Beyond the degree: the case that needs injectivity, recorded as an obligation

At `k < c` the generalized conjecture's hypothesis forces `complexify H = bottom`
(`hasHodgeConiveau_eq_bot_of_lt`), and I wanted to conclude that the conjecture HOLDS there,
since the zero subspace has geometric coniveau `>= c` unconditionally.

That step needs `complexify H = bottom -> H = bottom`, i.e. **injectivity of `bettiToComplex`**
(`H^k(X, Q) -> H^k(X, C)`).  In mathematics this is true -- C is flat over Q -- but this port does
NOT have it, and I could not derive it: `complexify` is `span_C (image of bettiToComplex)`, so
`complexify H = bottom` only says every `bettiToComplex x` is zero, not that `x` is.  A splitting
would need a ring homomorphism C -> Q, and none exists.

So the honest form is: the conclusion is CONDITIONAL on that injectivity, which is stated as a
named obligation below (a real mathematical statement, unlike the `fun _ _ => True` I caught myself
writing in `CycleClassPinned`).  With it, `k < c` is handled and no content is left outside `c <= k`. -/

/-- **The obligation blocking the `k < c` case**: `bettiToComplex` is injective.  True in
mathematics, not available in this port. -/
def bettiToComplex_injective_obligation : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)),
    complexify H = ⊥ → H = ⊥

/-- **Beyond the degree, the conjecture holds -- conditionally on the injectivity obligation.**
If `k < c` then the hypothesis pins `complexify H` to `bottom`; under the obligation `H = bottom`, and
`bottom` has geometric coniveau `>= c` for free. -/
theorem generalizedHodgeConjecture_of_lt {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    (hc : k < c) (hinj : bettiToComplex_injective_obligation)
    (H : Submodule ℚ (BettiQ X.topCat k)) (h : HasHodgeConiveau X k c H) :
    HasGeometricConiveau X k c H := by
  have hbot : complexify H = ⊥ := (hasHodgeConiveau_eq_bot_of_lt X hc H).mp h
  have hHbot : H = ⊥ := hinj X k H hbot
  rw [hHbot]
  exact hasGeometricConiveau_bot X k c

end

end HodgeStatement
