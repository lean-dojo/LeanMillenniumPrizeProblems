module

public import Vendored.Hodge.SpanSingleton
public import Vendored.Hodge.ConiveauTextbook
public import Vendored.Hodge.OrdinaryForms
public import Vendored.Hodge.HodgeComponentBasic
public import Vendored.Hodge.ConiveauVanishingComplexify

/-!
# The single-class and subspace wordings of the Hodge hypothesis are equivalent

The Clay statement quantifies over a single class `a` and asks whether `a` lies in a Hodge component.
The formal statement quantifies over a `Q`-subspace `H` and asks whether its coniveau reaches `p`.
`OrdinaryForms.ordinaryHodgeConjecture_iff_coniveauForm` already shows the two WORDINGS of the
conjecture agree.  This file closes the remaining gap at the level of a single instance:

    HasHodgeConiveau X (2p) p (Q . a)  <->  bettiToComplex a ∈ H^{p,p}

so for the line spanned by one class, the subspace condition and the component-membership condition
are the same condition.  Both directions use machinery already in this repository:

* forwards, `hasHodgeConiveau_two_mul_iff` gives `complexify (Q . a) ≤ H^{p,p}`, and the generator lies
  in the complexification (`bettiToComplex_mem_complexify`);
* backwards, `complexify_span_singleton_le` turns component membership of the generator into the
  subspace bound, and `hasHodgeConiveau_two_mul_iff` converts it back.

**Why this matters for the audit.**  A defect of the sort PR #9 found is a statement whose meaning
shifts depending on which of two natural descriptions is used.  This theorem removes that degree of
freedom for the ordinary conjecture's hypothesis at degree `2p`: whichever description a reader has
in mind, they are provably the same condition here.

**Not claimed.**  Nothing about `p != q` components, nothing about a class spanning a line that is
already Hodge (that would need the reverse containment, which needs the components to be disjoint),
and nothing about the conclusion of the conjecture.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

@[expose] public section

/-- **For a single class, the coniveau hypothesis and component membership coincide.**

`HasHodgeConiveau X (2p) p (Q . a)` holds exactly when `bettiToComplex a` lies in `H^{p,p}`. -/
theorem hasHodgeConiveau_span_singleton_iff_component {N d p : ℕ}
    (X : SmoothProjectiveVariety N d) (a : BettiQ X.topCat (2 * p)) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {a}) ↔
      bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) a ∈ hodgeComponent X (2 * p) p p := by
  constructor
  · intro h
    have hc : complexify (Submodule.span ℚ {a}) ≤ hodgeComponent X (2 * p) p p :=
      (hasHodgeConiveau_two_mul_iff X (H := Submodule.span ℚ {a})).mp h
    exact hc (bettiToComplex_mem_complexify (Submodule.subset_span (Set.mem_singleton a)))
  · intro hm
    exact (hasHodgeConiveau_two_mul_iff X (H := Submodule.span ℚ {a})).mpr
      (complexify_span_singleton_le X a hm)

/-- **The equivalence is consistent with the vacuity audit, and does not hide content in it.**

When the cohomology of that degree is trivial, the class is `0` and the spanned line is `⊥`, whose
complexification vanishes, so the coniveau hypothesis holds -- matching
`ordinaryConjecture_hypothesis_trivial_of_subsingleton` for the single-class wording.  Recording this
alongside the equivalence prevents it from being read as a statement that settles anything about
cohomology: it converts one description of the hypothesis into another, and both become vacuous
together exactly when `BettiQ` is trivial. -/
theorem hasHodgeConiveau_span_singleton_of_subsingleton {N d p : ℕ}
    (X : SmoothProjectiveVariety N d) [Subsingleton (BettiQ X.topCat ((2 * p : ℕ) : ℤ))]
    (a : BettiQ X.topCat ((2 * p : ℕ) : ℤ)) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {a}) := by
  have ha : a = 0 := Subsingleton.elim a 0
  rw [ha]
  have hbot : Submodule.span ℚ ({0} : Set (BettiQ X.topCat ((2 * p : ℕ) : ℤ))) = ⊥ := by
    rw [Submodule.span_singleton_eq_bot]
  exact hasHodgeConiveau_of_complexify_eq_bot X (by rw [hbot]; exact complexify_bot X) p

end

end HodgeStatement
