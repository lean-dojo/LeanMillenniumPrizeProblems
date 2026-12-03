module

public import Vendored.Hodge.VacuityAudit

/-!
# Bridge: one class in a Hodge component bounds the line it spans

`complexify_span_singleton_le`: if `bettiToComplex a ∈ H^{p,q}` then `complexify (ℚ · a) ≤ H^{p,q}`.

This is the missing direction for the classical wording of the *conclusion* of the conjecture, and it
is what makes the "single class" and "subspace" formulations interchangeable at the level of a Hodge
component rather than only at the level of the coniveau hypothesis.

## Why it was not immediate

`complexify` is `span_ℂ (bettiToComplex '' H)`, so a span-lemma argument has to go through an *element*
of that image, obtain it as `bettiToComplex y` with `y ∈ ℚ · a`, then write `y = c • a`, and only then
apply additivity/linearity.  Three attempts failed before this shape because

* `Submodule.span_le` needs `rintro`, not `intro x hx` -- the image subtype must be destructured; and
* `rw [Submodule.mem_span_singleton] at hy` does not fire when `hy` came from a rintro with the
  membership still displaying as `y ∈ ↑(ℚ ∙ a)`; naming it as an explicit `Submodule.span` membership
  first makes the rewrite match.

The second failure is the same class of mistake as the rewrite-direction errors in
`HodgeComponentVanishing`: guessing at the shape of the term rather than stating the shape.

**Not proved, not claimed:** anything about `H^{p,q}` being nonzero, or about the converse containment.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- If one class lies in `H^{p,q}`, then the whole line it spans complexifies into `H^{p,q}`. -/
theorem complexify_span_singleton_le {N d k p q : ℕ} (X : SmoothProjectiveVariety N d)
    (a : BettiQ X.topCat k)
    (h : bettiToComplex X.topCat k a ∈ hodgeComponent X k p q) :
    complexify (Submodule.span ℚ {a}) ≤ hodgeComponent X k p q := by
  unfold complexify
  refine Submodule.span_le.mpr ?_
  rintro x ⟨y, hy, rfl⟩
  -- Name the membership in `span` explicitly so the singleton rewrite can fire.
  have hy' : y ∈ Submodule.span ℚ ({a} : Set (BettiQ X.topCat k)) := hy
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hy'
  rw [map_smul]
  exact Submodule.smul_mem _ _ h

end

end HodgeStatement
