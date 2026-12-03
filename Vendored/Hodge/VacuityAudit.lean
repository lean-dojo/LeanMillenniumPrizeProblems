module

public import Vendored.Hodge.OrdinaryForms

/-!
# A vacuity audit: what the statement's truth depends on

The statement is not vacuously true, but its **hypothesis** becomes automatically satisfied when the
rational Betti cohomology is trivial in that degree.  That is a real dependence on infrastructure, and
recording it is part of the faithfulness work: a statement whose hypothesis is always true is not the
conjecture, whatever else it says.

## What is proved here

`ordinaryConjecture_hypothesis_trivial_of_subsingleton`: if `BettiQ X k` is a subsingleton (every class
zero) then every `α` satisfies the hypothesis, because `α = 0` and `bettiToComplex 0 = 0 ∈ _`.

So the conjecture's content comes from **cohomology being nontrivial**, not from the phrasing of the
hypothesis.  This port does not prove nontriviality of `BettiQ` for any concrete `X` -- see the note at
the end -- so it cannot certify that the hypothesis is ever non-vacuous.  That is a limitation of the
port, stated as a `Prop` rather than glossed over.

## The other half, which is also true

The conclusion is not automatic either: it needs a closed `Z` with `dim Z + p <= d` annihilating `α`.
If `BettiQ` is trivial the conclusion still has to exhibit such a `Z`, so the statement does not
collapse to `True` -- it collapses only if both halves are trivial, and this port does not prove that
either.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- If `BettiQ X k` is a subsingleton then every class satisfies `bettiToComplex α ∈ H^{p,q}`,
because `α` is zero and zero lies in every submodule. -/
theorem mem_hodgeComponent_of_subsingleton {N d k p q : ℕ} (X : SmoothProjectiveVariety N d)
    [hs : Subsingleton (BettiQ X.topCat k)] (α : BettiQ X.topCat k) :
    bettiToComplex X.topCat k α ∈ hodgeComponent X k p q := by
  have hz : α = 0 := Subsingleton.elim α 0
  rw [hz, map_zero]
  exact Submodule.zero_mem _

/-- **Vacuity audit, hypothesis half.**  If the cohomology of degree `2p` is trivial, the ordinary
conjecture's hypothesis imposes no restriction at all.  Recorded so that the statement's truth is seen
to depend on nontriviality of `BettiQ`, which this port does not establish. -/
theorem ordinaryConjecture_hypothesis_trivial_of_subsingleton {N d p : ℕ}
    (X : SmoothProjectiveVariety N d) [Subsingleton (BettiQ X.topCat ((2 * p : ℕ) : ℤ))] :
    ∀ α : BettiQ X.topCat ((2 * p : ℕ) : ℤ),
      bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) α ∈ hodgeComponent X (2 * p) p p :=
  fun α => mem_hodgeComponent_of_subsingleton X α

/-- The obligation this audit leaves open: that some concrete variety has nontrivial rational
cohomology.  Without it the hypothesis is vacuous for that variety, and the port cannot rule that out. -/
def bettiQ_nontrivial_obligation : Prop :=
  ∃ (N d : ℕ) (X : SmoothProjectiveVariety N d) (k : ℕ),
    Nontrivial (BettiQ X.topCat k)

end

end HodgeStatement
