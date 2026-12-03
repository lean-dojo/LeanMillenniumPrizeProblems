module

public import Vendored.Hodge.ConiveauTextbook

/-!
# The Hodge-coniveau classes form a family closed under joins

`hasHodgeConiveau_sup`: if two rational subspaces each have Hodge coniveau `≥ c`, so does their join
`H₁ ⊔ H₂`.  Proved, no `sorry`.

This is what makes Grothendieck's coniveau filtration definable: "the maximal sub-Hodge structure of
Hodge coniveau `≥ c`" presupposes that the family is closed under joins.  Without this theorem,
"Hodge coniveau `≥ c`" would only be a property of individual subspaces, and the filtration could not be
built from it.

## Three traps this proof avoids, each of which cost attempts

**(1) Distributivity is FALSE for subspaces.**  The tempting route is
`(a ⊔ b) ⊓ c = (a ⊓ c) ⊔ (b ⊓ c)`.  In `ℝ²` take `a = span e₁`, `b = span e₂`, `c = span (e₁ + e₂)`:
the left side is `c`, the right side is `⊥`.  The submodule lattice is modular, not distributive.

**(2) `Submodule.coe_sup` is the SUM, not the UNION.**  It states `↑(p ⊔ p') = ↑p + ↑p'`, the set of
pairwise sums, which is larger than `↑p ∪ ↑p'`.  So the join of complexifications cannot be read off
from `Set.image_union`.

**(3) `Submodule.map` cannot be used across `ℚ` and `ℂ`.**  `map` needs a ring homomorphism
`σ₁₂ : R →+* R₂`; a `ℚ`-subspace mapped into a `ℂ`-subspace has no such instance here.

**Not proved, not claimed:** the analogue for `⊓` (false in the naive form, since complexification does
not commute with intersection), and the conjecture itself.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! Expose the declarations: without this the module compiles but exports nothing. -/
@[expose] public section

/-- **Complexification sends joins to joins.**

`≤`: an element of `complexify (H₁ ⊔ H₂)` is a `ℂ`-combination of points `f (a + b)` with `a ∈ H₁`,
`b ∈ H₂`; but `f (a + b) = f a + f b` lies in `complexify H₁ ⊔ complexify H₂` already, so the whole span
does.
`≥`: monotonicity of `complexify`. -/
theorem complexify_sup {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H₁ H₂ : Submodule ℚ (BettiQ X.topCat k)) :
    complexify (H₁ ⊔ H₂) = complexify H₁ ⊔ complexify H₂ := by
  refine le_antisymm ?_ ?_
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨w, hw, rfl⟩
    rw [Submodule.coe_sup, Set.mem_add] at hw
    obtain ⟨a, ha, b, hb, rfl⟩ := hw
    rw [map_add]
    exact Submodule.add_mem_sup (bettiToComplex_mem_complexify ha) (bettiToComplex_mem_complexify hb)
  · exact sup_le (complexify_mono le_sup_left) (complexify_mono le_sup_right)

/-- **The Hodge-coniveau condition is closed under joins.** -/
theorem hasHodgeConiveau_sup {N d : ℕ} (X : SmoothProjectiveVariety N d) {k c : ℕ}
    {H₁ H₂ : Submodule ℚ (BettiQ X.topCat k)}
    (h₁ : HasHodgeConiveau X k c H₁) (h₂ : HasHodgeConiveau X k c H₂) :
    HasHodgeConiveau X k c (H₁ ⊔ H₂) := by
  unfold HasHodgeConiveau at h₁ h₂ ⊢
  -- Name the two complexifications so that every step has a fixed type.
  set A : Submodule ℂ (BettiC X.topCat k) := complexify H₁ with hA
  set B : Submodule ℂ (BettiC X.topCat k) := complexify H₂ with hB
  have hsub : complexify (H₁ ⊔ H₂) = A ⊔ B := by
    rw [hA, hB]
    exact complexify_sup X k H₁ H₂
  -- The coniveau equations, restated on A and B.  Do NOT unfold A and B in the goal.
  have hA' : A = ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      A ⊓ hodgeComponent X k p.1 (k - p.1) := by
    rw [hA]
    exact h₁
  have hB' : B = ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      B ⊓ hodgeComponent X k p.1 (k - p.1) := by
    rw [hB]
    exact h₂
  rw [hsub]
  -- Pin the index family's type: without it `iSup`/`sup_le` leave the lattice as a metavariable
  -- and typeclass resolution gets stuck ("CompleteLattice ?m").
  have hboundA : A ≤ ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      (A ⊔ B) ⊓ hodgeComponent X k p.1 (k - p.1) := by
    calc A = ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
          A ⊓ hodgeComponent X k p.1 (k - p.1) := hA'
      _ ≤ ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
          (A ⊔ B) ⊓ hodgeComponent X k p.1 (k - p.1) := by
        refine iSup₂_le fun p hp => ?_
        exact le_iSup₂_of_le p hp (inf_le_inf_right _ le_sup_left)
  have hboundB : B ≤ ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      (A ⊔ B) ⊓ hodgeComponent X k p.1 (k - p.1) := by
    calc B = ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
          B ⊓ hodgeComponent X k p.1 (k - p.1) := hB'
      _ ≤ ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
          (A ⊔ B) ⊓ hodgeComponent X k p.1 (k - p.1) := by
        refine iSup₂_le fun p hp => ?_
        exact le_iSup₂_of_le p hp (inf_le_inf_right _ le_sup_right)
  have htop : (⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      (A ⊔ B) ⊓ hodgeComponent X k p.1 (k - p.1)) ≤ A ⊔ B := by
    refine iSup₂_le fun p hp => ?_
    exact inf_le_left
  exact le_antisymm (sup_le hboundA hboundB) htop

end

end HodgeStatement
