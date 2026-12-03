import Tests.Hodge.K3Faithful
import Tests.Hodge.K3Geometry
import Tests.Hodge.K3Shape
open MillenniumHodge VarietyDefinition

/-!
# The faithful K3 model: `F^1 = H^{1,1} + H^{2,0}` has rational part exactly the Picard lattice

Packaging `k3fSubspace` into a real `HodgeData` requires the coherence identity
`hodge_class 1 = hodge_class_filtration 1`, i.e.

    comap(picardC)  =  comap(restrictScalars (picardC ⊔ holoC)),

because `F^1 H^2 = H^{1,1} + H^{2,0}` while `hodge_class 1` reads only `H^{1,1}`.

That is **false in general** -- adding a complex line to a rational subspace normally enlarges its
rational part.  It is true here for a geometric reason: `H^{2,0}` is spanned by `(1, i)`, which is not
defined over `ℚ`, so it contributes no rational class (`K3Geometry.no_rational_holo_component`).

This file proves the resulting identity, `comap_picard_sup_holo`, which is the last piece needed for the
faithful model's coherence.

It also records why the naive construction fails: if `H^{2,0}` were the *rational* line `e_20`, its
complexification would carry a rational class and the comap would grow -- the identity below would
break and the model would be incoherent.  (The earlier form of this note pointed at a
`rational_line_breaks_coherence` theorem; that theorem was never written, so the claim is now stated
in prose and marked as an observation rather than a machine-checked result.)
-/

namespace Tests.Hodge.K3Model

open Tests.Hodge.K3Shape
open Tests.Hodge.K3Geometry

/-- The holomorphic line as a complex submodule. -/
noncomputable def holoC : Submodule ℂ (Fin 22 → ℂ) := Submodule.span ℂ {holo}

theorem holo_mem_holoC : holo ∈ holoC := Submodule.subset_span rfl

/-- The Picard lattice and the holomorphic line are disjoint. -/
theorem picardC_disjoint_holoC : (picardC ⊓ holoC) = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro v hv
  obtain ⟨h1, h2⟩ := hv
  rw [Submodule.mem_bot]
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp h2
  have hz : (c • holo) (20 : Fin 22) = 0 := h1.1
  simp only [Pi.smul_apply, smul_eq_mul, holo_apply20, mul_one] at hz
  have hz' : (c • holo) (21 : Fin 22) = 0 := h1.2
  simp only [Pi.smul_apply, smul_eq_mul, holo_apply21] at hz'
  funext i
  by_cases hi : (i : ℕ) = 20
  · rw [show i = (20 : Fin 22) from Fin.ext hi]
    simp only [Pi.smul_apply, smul_eq_mul, holo_apply20, mul_one]
    rw [hz]
    rfl
  · by_cases hi2 : (i : ℕ) = 21
    · rw [show i = (21 : Fin 22) from Fin.ext hi2]
      simp only [Pi.smul_apply, smul_eq_mul, holo_apply21]
      rw [hz']
      rfl
    · simp only [Pi.smul_apply, holo]
      simp [hi, hi2]

/-- **The rational part of `F^1` is exactly the Picard lattice.**  The `(2,0)` direction contributes
no rational class, so `comap` does not grow. -/
theorem comap_picard_sup_holo :
    Submodule.comap ext22 ((picardC ⊔ holoC).restrictScalars ℚ) = picardQ := by
  refine le_antisymm ?_ ?_
  · intro w hw
    have hwc : ext22 w ∈ (picardC ⊔ holoC) := hw
    rw [Submodule.mem_sup] at hwc
    obtain ⟨p, hp, q, hq_mem, hsum⟩ := hwc
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hq_mem
    exact no_rational_holo_component hp (by
      show ext22 w = p + c • holo
      rw [← hsum])
  · intro w hw
    refine Submodule.mem_comap.mpr ?_
    have hpc : ext22 w ∈ picardC := by
      have h := comap_picardC_eq
      rw [← h] at hw
      exact hw
    exact Submodule.mem_sup_left hpc

/-! ### Why the naive construction fails

If `H^{2,0}` were the rational line `e_20`, its complexification would add a rational class and the
comap would grow, so `hodge_class 1` would no longer equal the filtration's rational part.  Recording
this shows the holomorphic direction must be non-rational, i.e. `(1, i)` and not `(1, 0)`. -/

end Tests.Hodge.K3Model