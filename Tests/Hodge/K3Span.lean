import Tests.Hodge.K3Final
open MillenniumHodge VarietyDefinition

/-!
# The conjugate pair spans the K3 tail, hence the three summands span `H^2`

`K3Final` proves `holoC ⊓ holoBarC = ⊥` and the degree-1 filtration.  The **spanning** anchor
`picardC ⊔ holoC ⊔ holoBarC = ⊤` needs the conjugate pair `holo = (1, i)`, `holoBar = (1, -i)`
to span the two-dimensional tail `ℂ e20 ⊕ ℂ e21`.

* `avg_coords`  -- `(1/2)•holo + (1/2)•holoBar` has coordinates `(1, 0)`, i.e. is `e20`.
* `e20_mem_holo_sup` -- hence `e20` lies in `holoC ⊔ holoBarC`.
* `diff_coords` -- `(-i/2)•holo + (i/2)•holoBar` has coordinates `(0, 1)`, i.e. is `e21`.
* `e21_mem_holo_sup` -- hence `e21` too.
* `picard_sup_span` -- consequently every vector of `ℂ^22` is Picard + tail.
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

/-- The conjugate difference has coordinates `(0, 1)`. -/
theorem diff_coords :
    ((-(Complex.I / 2) : ℂ) • holo + (Complex.I / 2 : ℂ) • holoBar) (20 : Fin 22) = 0 ∧
      ((-(Complex.I / 2) : ℂ) • holo + (Complex.I / 2 : ℂ) • holoBar) (21 : Fin 22) = 1 := by
  refine ⟨?_, ?_⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo_apply20, holoBar_20]
    ring
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo_apply21, holoBar_21]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination (-(1 : ℂ)) * hI

/-- `e20` lies in `holoC ⊔ holoBarC`, by explicit coefficients. -/
theorem e20_mem_holo_sup :
    (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0) ∈ (holoC ⊔ holoBarC) := by
  refine Submodule.mem_sup.mpr ⟨(1 / 2 : ℂ) • holo, ?_, (1 / 2 : ℂ) • holoBar, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · funext i
    by_cases h : (i : ℕ) = 20
    · have hie : i = (20 : Fin 22) := Fin.ext h
      rw [hie, avg_coords.1]
      simp
    · by_cases h2 : (i : ℕ) = 21
      · have hie : i = (21 : Fin 22) := Fin.ext h2
        rw [hie, avg_coords.2]
        simp [h]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo, holoBar, h, h2]
        simp

/-- `e21` lies in `holoC ⊔ holoBarC`, by explicit coefficients. -/
theorem e21_mem_holo_sup :
    (fun i : Fin 22 => if (i : ℕ) = 21 then (1 : ℂ) else 0) ∈ (holoC ⊔ holoBarC) := by
  refine Submodule.mem_sup.mpr
    ⟨(-(Complex.I / 2) : ℂ) • holo, ?_, (Complex.I / 2 : ℂ) • holoBar, ?_, ?_⟩
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span rfl)
  · funext i
    by_cases h : (i : ℕ) = 20
    · have hie : i = (20 : Fin 22) := Fin.ext h
      rw [hie, diff_coords.1]
      simp [hie]
    · by_cases h2 : (i : ℕ) = 21
      · have hie : i = (21 : Fin 22) := Fin.ext h2
        rw [hie, diff_coords.2]
        simp
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, holo, holoBar, h, h2]
        simp

/-- **The three summands span `H^2`.**  Picard (coords 0..19) plus the conjugate pair, which covers
coords 20 and 21. -/
theorem picard_sup_span :
    (⊤ : Submodule ℂ (Fin 22 → ℂ)) = picardC ⊔ holoC ⊔ holoBarC := by
  refine le_antisymm ?_ le_top
  intro v _
  -- the Picard part: everything below coordinate 20, zeros at 20 and 21
  set a : Fin 22 → ℂ := fun i => if (i : ℕ) = 20 ∨ (i : ℕ) = 21 then 0 else v i with ha
  have ha_mem : a ∈ picardC := by
    refine ⟨?_, ?_⟩
    · show (if ((20 : Fin 22) : ℕ) = 20 ∨ ((20 : Fin 22) : ℕ) = 21 then (0 : ℂ) else v 20) = 0
      simp
    · show (if ((21 : Fin 22) : ℕ) = 20 ∨ ((21 : Fin 22) : ℕ) = 21 then (0 : ℂ) else v 21) = 0
      simp
  -- the tail part: v20 • e20 + v21 • e21, which lives in holoC ⊔ holoBarC
  have hsplit : v = a + (v 20 • (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0)
      + v 21 • (fun i : Fin 22 => if (i : ℕ) = 21 then (1 : ℂ) else 0)) := by
    funext i
    by_cases h : (i : ℕ) = 20
    · have hie : i = (20 : Fin 22) := Fin.ext h
      simp [ha, hie]
    · by_cases h2 : (i : ℕ) = 21
      · have hie : i = (21 : Fin 22) := Fin.ext h2
        simp [ha, hie]
      · simp [ha, h, h2]
  have htail : v 20 • (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0)
      + v 21 • (fun i : Fin 22 => if (i : ℕ) = 21 then (1 : ℂ) else 0) ∈ (holoC ⊔ holoBarC) :=
    Submodule.add_mem _
      (Submodule.smul_mem _ _ e20_mem_holo_sup)
      (Submodule.smul_mem _ _ e21_mem_holo_sup)
  rw [hsplit, sup_assoc]
  have ha' : a ∈ picardC ⊔ (holoC ⊔ holoBarC) := Submodule.mem_sup_left ha_mem
  have htail' : v 20 • (fun i : Fin 22 => if (i : ℕ) = 20 then (1 : ℂ) else 0)
      + v 21 • (fun i : Fin 22 => if (i : ℕ) = 21 then (1 : ℂ) else 0)
      ∈ picardC ⊔ (holoC ⊔ holoBarC) := Submodule.mem_sup_right htail
  exact Submodule.add_mem _ ha' htail'

end Tests.Hodge.K3Span