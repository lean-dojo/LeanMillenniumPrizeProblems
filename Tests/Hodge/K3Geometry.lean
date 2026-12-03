import Tests.Hodge.K3Faithful
open MillenniumHodge VarietyDefinition

/-!
# Why a K3 Hodge decomposition can be coherent: `H^{2,0}` carries no rational class

The subtlety with `k3fSubspace` is that the filtration `F^1 H^2` is
`H^{1,1} + H^{2,0}`, while `hodge_class 1` reads only `H^{1,1}`.  Coherence needs
`hodge_class 1 = hodge_class_filtration 1`, which would **fail** if a nonzero rational vector could
complexify into `H^{2,0}`.

It cannot, and this file proves it: the holomorphic 2-form direction has an *imaginary* coordinate
(component 21 is `i` while component 20 is `1`), so no vector of the form `algMap w` lies in
`picard + span(holo)` unless `w` already lies in the Picard lattice.

Concretely `no_rational_holo_component`: if `ext22 w = p + c • holo` with `p` in the Picard
lattice, then `w` is in the Picard lattice.  Two coordinates suffice:

* `w 20 = c`  (the `1` in `holo`'s 20th slot),
* `w 21 = c * I` (the `i` in its 21st slot),

and both are `algebraMap` images of rationals, i.e. real, so `c = 0`.

This is the piece that makes the faithful model's coherence *provable* rather than accidental --
and it is why the `(2,0)` direction must be the complex line `(1, i)` rather than a rational line.
-/

namespace Tests.Hodge.K3Geometry

open Tests.Hodge.K3Shape

/-- The holomorphic 2-form direction: `1` in coordinate 20 and `i` in coordinate 21. -/
def holo : Fin 22 → ℂ := fun i =>
  if (i : ℕ) = 20 then 1 else if (i : ℕ) = 21 then Complex.I else 0

theorem holo_apply20 : holo 20 = 1 := by
  show (if ((20 : Fin 22) : ℕ) = 20 then (1 : ℂ)
    else if ((20 : Fin 22) : ℕ) = 21 then Complex.I else 0) = 1
  simp

theorem holo_apply21 : holo 21 = Complex.I := by
  show (if ((21 : Fin 22) : ℕ) = 20 then (1 : ℂ)
    else if ((21 : Fin 22) : ℕ) = 21 then Complex.I else 0) = Complex.I
  simp

/-- **No rational class has a holomorphic-2-form component.** -/
theorem no_rational_holo_component {w : Fin 22 → ℚ} {p : Fin 22 → ℂ} {c : ℂ}
    (hp : p ∈ picardC) (hw : ext22 w = p + c • holo) : w ∈ picardQ := by
  have h20 : (algebraMap ℚ ℂ (w 20) : ℂ) = c := by
    have h := congrFun hw (20 : Fin 22)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [holo_apply20, mul_one] at h
    have hq : p (20 : Fin 22) = 0 := hp.1
    rw [hq, zero_add] at h
    show (algebraMap ℚ ℂ) (w 20) = c
    rw [show (algebraMap ℚ ℂ) (w 20) = ext22 w 20 from rfl]
    exact h
  have h21 : (algebraMap ℚ ℂ (w 21) : ℂ) = c * Complex.I := by
    have h := congrFun hw (21 : Fin 22)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [holo_apply21] at h
    have hq : p (21 : Fin 22) = 0 := hp.2
    rw [hq, zero_add] at h
    show (algebraMap ℚ ℂ) (w 21) = c * Complex.I
    rw [show (algebraMap ℚ ℂ) (w 21) = ext22 w 21 from rfl]
    exact h
  have hc0 : (algebraMap ℚ ℂ (w 20) : ℂ) = 0 := by
    have hcomb : (algebraMap ℚ ℂ (w 21) : ℂ) = (algebraMap ℚ ℂ (w 20) : ℂ) * Complex.I := by
      rw [h21, h20]
    have h := congrArg Complex.im hcomb
    simp only [Complex.mul_im, mul_zero, add_zero, Complex.I_re, Complex.I_im] at h
    simpa using h.symm
  refine ⟨?_, ?_⟩
  · exact (algebraMap ℚ ℂ).injective (by simpa using hc0)
  · have hc0' : c = 0 := h20 ▸ hc0
    have hz : (algebraMap ℚ ℂ) (w 21) = (algebraMap ℚ ℂ) 0 := by
      rw [h21, hc0', zero_mul, map_zero]
    exact (algebraMap ℚ ℂ).injective hz

end Tests.Hodge.K3Geometry
