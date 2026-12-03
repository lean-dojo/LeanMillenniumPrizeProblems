import Tests.Hodge.K3Shape
import Tests.Hodge.K3Faithful

/-!
# The defect I found in my own K3 model, recorded as a theorem

`K3Shape.k3Data` has the right `b_2 = 22` and the right `h^{1,1} = 20`, is coherent, and is
pairwise-disjoint.  It looked like a faithful model.  It is **not**: it carries only the `(1,1)`
summand, so its Hodge decomposition covers only the 20-dimensional Picard lattice, not `H^2`.

`k3Data_decomposition_does_not_span` states and proves that.  It is here, as a theorem rather than a
comment, because the earlier rounds had already certified coherence, disjointness and content, and a
reader would otherwise reasonably conclude the model was complete.  Coherence and disjointness do not
imply spanning, and I had not checked spanning.

`K3Faithful.k3f_decomposition_spans` is the fix.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.K3Defect

open Tests.Hodge.K3Shape

/-- **The defect.**  The `(1,1)`-only decomposition does not span `H^2`. -/
theorem k3Data_decomposition_does_not_span (X : SmoothProjectiveVariety ℂ) :
    (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = 2), (k3Data X).hodge_subspace 2 p q) ≠ ⊤ := by
  intro h
  -- the supremum is contained in the Picard lattice
  have hspan : (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = 2),
      (k3Data X).hodge_subspace 2 p q) ≤ picardC := by
    refine iSup_le fun p => iSup_le fun q => iSup_le fun _ => ?_
    by_cases hpq : p = 1 ∧ q = 1 ∧ 2 = 2
    · show (if p = 1 ∧ q = 1 ∧ 2 = 2 then picardC else (⊥ : Submodule ℂ (Fin 22 → ℂ))) ≤ picardC
      rw [if_pos hpq]
    · show (if p = 1 ∧ q = 1 ∧ 2 = 2 then picardC else (⊥ : Submodule ℂ (Fin 22 → ℂ))) ≤ picardC
      rw [if_neg hpq]
      exact bot_le
  rw [h] at hspan
  -- but a tail vector is in the whole group and not in the lattice
  have hmem : (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0) ∈ picardC :=
    hspan Submodule.mem_top
  have h20 : (if ((20 : Fin 22) : ℕ) = 20 then (1 : ℂ) else 0) = (0 : ℂ) := hmem.1
  simp at h20

end Tests.Hodge.K3Defect