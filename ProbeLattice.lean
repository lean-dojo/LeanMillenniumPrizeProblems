import Problems.Hodge.Millennium
open MillenniumHodge VarietyDefinition
universe u1 u2 u3
example {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1,u2,u3} X)
    [Nontrivial (d.cohomology_c 2)] :
    (⊤ : Submodule ℂ (d.cohomology_c 2)) ≠ ⊥ := by
  intro h
  have : Subsingleton (d.cohomology_c 2) :=
    ⟨fun a b => by
      have : a ∈ (⊤ : Submodule ℂ (d.cohomology_c 2)) := Submodule.mem_top
      rw [h] at this
      have : b ∈ (⊥ : Submodule ℂ (d.cohomology_c 2)) := by simpa [h] using this.symm ▸ Submodule.mem_top
      simpa using this⟩
  exact absurd this (not_subsingleton _)
