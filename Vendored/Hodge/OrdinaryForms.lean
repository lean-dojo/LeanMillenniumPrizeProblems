module

public import Vendored.Hodge.ConiveauTextbook
public import Vendored.Hodge.Statement

/-!
# Two equivalent forms of the ordinary Hodge conjecture

The ordinary conjecture can be phrased two ways:

* **direct form** (what `Statement.lean` states): for `α ∈ H^{2p}(X, ℚ)` with
  `bettiToComplex α ∈ H^{p,p}`, there is a closed `Z` of codimension `≥ p` with `α ↦ 0` in `H^{2p}(X \ Z)`;
* **coniveau form**: for `α` whose spanning line `ℚ ∙ α` has **Hodge coniveau `≥ p`** in degree `2p`,
  the same conclusion.

`ordinaryHodgeConjecture_iff_coniveauForm` proves they are equivalent for every `X`, `p`.  This is a
statement-level faithfulness check, not a new hypothesis about the conjecture: it says the conjecture's
own wording does not secretly depend on which of the two descriptions of "Hodge class" is used.  It is
possible only because `hasHodgeConiveau_two_mul_iff` (previous round) identifies the two descriptions
in both directions.

**Not proved, not claimed:** `OrdinaryHodgeConjecture` itself.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- The direct classical hypothesis implies the coniveau one: the line spanned by a single class whose
complexification lies in `H^{p,p}` has Hodge coniveau `≥ p`. -/
theorem hasHodgeConiveau_span_singleton_of_mem {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : BettiQ X.topCat ((2 * p : ℕ) : ℤ))
    (hα : bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) α ∈ hodgeComponent X (2 * p) p p) :
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {α}) := by
  refine hasHodgeConiveau_two_mul_of_le_component X p (Submodule.span ℚ {α}) ?_
  -- `complexify (ℚ ∙ α) = span_ℂ {bettiToComplex α}`, which lies in `H^{p,p}` by `hα`.
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨x, hx, rfl⟩
  have hx' : x ∈ Submodule.span ℚ ({α} : Set (BettiQ X.topCat ((2 * p : ℕ) : ℤ))) := hx
  obtain ⟨q, rfl⟩ := Submodule.mem_span_singleton.mp hx'
  rw [map_smul]
  exact Submodule.smul_mem _ _ hα

/-- Conversely the coniveau hypothesis implies the direct one: if the line `ℚ ∙ α` has Hodge coniveau
`≥ p`, then `bettiToComplex α ∈ H^{p,p}`. -/
theorem mem_hodgeComponent_of_span_singleton {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : BettiQ X.topCat ((2 * p : ℕ) : ℤ))
    (h : HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {α})) :
    bettiToComplex X.topCat ((2 * p : ℕ) : ℤ) α ∈ hodgeComponent X (2 * p) p p :=
  hasHodgeConiveau_two_mul_le_component X p (Submodule.span ℚ {α}) h
    (bettiToComplex_mem_complexify (Submodule.subset_span (Set.mem_singleton α)))

/-- The ordinary conjecture in coniveau form: the hypothesis is stated via Hodge coniveau of the line
spanned by `α` rather than via `bettiToComplex α ∈ H^{p,p}`. -/
def OrdinaryHodgeConjectureConiveauForm : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ)
    (α : BettiQ X.topCat ((2 * p : ℕ) : ℤ)),
    HasHodgeConiveau X (2 * p) p (Submodule.span ℚ {α}) →
    ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
      Z ⊆ X.carrier ∧
      zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
      bettiQRestrict X.topCat (X.complOpen Z hZ) ((2 * p : ℕ) : ℤ) α = 0

/-- **The two forms of the ordinary conjecture are equivalent.**  The wording of the Clay statement
therefore does not depend on which description of "Hodge class" is used. -/
theorem ordinaryHodgeConjecture_iff_coniveauForm :
    OrdinaryHodgeConjecture ↔ OrdinaryHodgeConjectureConiveauForm := by
  constructor
  · intro h N d X p α hα
    exact h X p α (mem_hodgeComponent_of_span_singleton X p α hα)
  · intro h N d X p α hα
    exact h X p α (hasHodgeConiveau_span_singleton_of_mem X p α hα)

end

end HodgeStatement
