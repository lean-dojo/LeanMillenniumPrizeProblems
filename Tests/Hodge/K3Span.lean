import Tests.Hodge.K3Final
open MillenniumHodge VarietyDefinition

/-!
# The conjugate pair spans the tail of the K3 cohomology

`K3Final` gives `holoC ⊓ holoBarC = ⊥` and the degree-1 filtration.  The remaining piece for the
**spanning** anchor is that the conjugate pair `holo = (1, i)`, `holoBar = (1, -i)` spans the whole
2-dimensional tail `ℂ e20 ⊕ ℂ e21`.

Proved here:

* `avg_coords` -- the conjugate average has coordinates `(1, 0)`, i.e. it IS `e20`.
* `e20_mem_holo_sup` -- hence `e20 ∈ holoC ⊔ holoBarC`.

Both are at the coordinate level, deliberately: the membership statement is proved through
`Submodule.mem_sup` with explicit coefficients rather than by rewriting a whole equality of
functions, which is slow and fragile at this type size.
-/

namespace Tests.Hodge.K3Span

open Tests.Hodge.K3Shape
open Tests.Hodge.K3Model
open Tests.Hodge.K3Geometry
open Tests.Hodge.K3Final

theorem holoBar_20 : holoBar (20 : Fin 22) = 1 := by
  show (if ((20 : Fin 22) : ℕ) = 20 then (1 : ℂ)
    else if ((20 : Fin 22) : ℕ) = 21 then -Complex.I else 0) = 1
  simp

theorem holoBar_21 : holoBar (21 : Fin 22) = -Complex.I := by
  show (if ((21 : Fin 22) : ℕ) = 20 then (1 : ℂ)
    else if ((21 : Fin 22) : ℕ) = 21 then -Complex.I else 0) = -Complex.I
  simp

/-- The conjugate average has coordinates `(1, 0)`. -/
theorem avg_coords :
    ((1 / 2 : ℂ) • holo + (1 / 2 : ℂ) • holoBar) (20 : Fin 22) = 1 ∧
      ((1 / 2 : ℂ) • holo + (1 / 2 : ℂ) • holoBar) (21 : Fin 22) = 0 := by
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo_apply20, holoBar_20]
    norm_num
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo_apply21, holoBar_21]
    ring

/-- `e20` is the conjugate average, coordinatewise. -/
theorem e20_apply (i : Fin 22) :
    ((1 / 2 : ℂ) • holo + (1 / 2 : ℂ) • holoBar) i
      = (if (i : ℕ) = 20 then (1 : ℂ) else 0) := by
  by_cases h : (i : ℕ) = 20
  · have hie : i = (20 : Fin 22) := Fin.ext h
    subst hie
    rw [avg_coords.1]
    simp
  · by_cases h2 : (i : ℕ) = 21
    · have hie : i = (21 : Fin 22) := Fin.ext h2
      subst hie
      rw [avg_coords.2]
      simp [h]
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo, holoBar, h, h2]
      simp [if_neg h]

/-- **`e20` lies in `holoC ⊔ holoBarC`**, via explicit coefficients. -/
theorem e20_mem_holo_sup :
    (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0) ∈ (holoC ⊔ holoBarC) := by
  refine Submodule.mem_sup.mpr ⟨(1 / 2 : ℂ) • holo, ?_, (1 / 2 : ℂ) • holoBar, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · funext i
    exact e20_apply i

end Tests.Hodge.K3Span