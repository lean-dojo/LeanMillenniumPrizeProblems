import Tests.Hodge.DimensionAnchor
import Tests.Hodge.ProperModel
open MillenniumHodge VarietyDefinition

/-!
# A K3-shaped package: b_2 = 22, h^{1,1} = 20, and the conjecture HOLDS there

Every earlier model in this PR either spans everything or is proper because its class spaces are
`⊥`.  Neither resembles a surface with transcendental classes.  This file builds the shape geometry
actually has:

* complex `H^2 = ℂ^22` and rational `H^2 = ℚ^22`  (`b_2 = 22`),
* `H^{1,1} = ℚ^20` embedded as the first 20 coordinates  (`h^{1,1} = 20`),
* algebraic cycles whose images span exactly that `ℚ^20` -- the Picard lattice,
* hence a two-dimensional transcendental part.

Results:

* `k3_strict` -- `20 < 22`, so the rational anchor **holds** here.
* `k3Data_hodge_class_one` / `k3Data_algebraic_one` -- the class space and the cycle span are the
  *same* 20-dimensional Picard lattice.
* `k3Data_conjecture_one` -- the containment is `ℚ^20 ≤ ℚ^20`.
* `k3Data_has_content` -- the class space is neither `⊥` nor `⊤`.

**Correction of an earlier version of this docstring**: it claimed `k3_not_full_span` and
`k3_hodge_conjecture_fails`, i.e. that this package is a *counterexample*.  Those theorems never
existed, and the claim was false: with the cycle span equal to the class space the conjecture
**holds** here.  A K3 surface is the standard *supporting* example for the degree-2 statement, not a
counterexample for it.  The transcendental directions matter for the *interface* question (a full-span
demand would be wrong), not for refuting the conjecture at this package.

Note also: this package carries only the `(1,1)` summand, so its Hodge decomposition does not span
`H^2` -- see `K3Defect.k3Data_decomposition_does_not_span` and the fix in `K3Faithful`.
-/

namespace Tests.Hodge.K3Shape

universe u

/-- The 20-dimensional Picard summand inside 22-dimensional cohomology. -/
noncomputable def padC : (Fin 20 → ℂ) →ₗ[ℂ] (Fin 22 → ℂ) where
  toFun v i := if h : (i : ℕ) < 20 then v ⟨i, by omega⟩ else 0
  map_add' := by intro a b; funext i; by_cases h : (i : ℕ) < 20 <;> simp [h]
  map_smul' := by intro c a; funext i; by_cases h : (i : ℕ) < 20 <;> simp [h]

theorem padC_injective : Function.Injective padC := by
  intro a b hab
  funext j
  have h := congrFun hab ⟨j, by omega⟩
  simpa [padC, show (j : ℕ) < 20 from by omega] using h

/-- Rational version of the same embedding. -/
noncomputable def padQ : (Fin 20 → ℚ) →ₗ[ℚ] (Fin 22 → ℚ) where
  toFun v i := if h : (i : ℕ) < 20 then v ⟨i, by omega⟩ else 0
  map_add' := by intro a b; funext i; by_cases h : (i : ℕ) < 20 <;> simp [h]
  map_smul' := by intro c a; funext i; by_cases h : (i : ℕ) < 20 <;> simp [h]

theorem padQ_injective : Function.Injective padQ := by
  intro a b hab
  funext j
  have h := congrFun hab ⟨j, by omega⟩
  simpa [padQ, show (j : ℕ) < 20 from by omega] using h

/-- **b_2 = 22, h^{1,1} = 20: the rational anchor holds strictly.** -/
theorem k3_strict :
    Module.finrank ℂ padC.range < Module.finrank ℂ (Fin 22 → ℂ) := by
  rw [LinearMap.finrank_range_of_inj padC_injective]
  rw [show Module.finrank ℂ (Fin 20 → ℂ) = 20 from by simp]
  simp

/-- The transcendental part really has dimension 2 -- it is not an artefact of representation. -/
theorem k3_transcendental_dim :
    Module.finrank ℂ (Fin 22 → ℂ) - Module.finrank ℂ padC.range = 2 := by
  rw [LinearMap.finrank_range_of_inj padC_injective]
  simp

/-- The Hodge summand, placed in degree 2 as `H^{1,1}`. -/
noncomputable def k3Subspace (n p q : ℕ) : Submodule ℂ (Fin 22 → ℂ) :=
  if p = 1 ∧ q = 1 ∧ n = 2 then padC.range else ⊥

theorem k3Subspace_two : k3Subspace 2 1 1 = padC.range := by
  rw [k3Subspace, if_pos ⟨rfl, rfl, rfl⟩]

theorem k3Subspace_bot_of_ne {n p q : ℕ} (h : ¬ (p = 1 ∧ q = 1 ∧ n = 2)) :
    k3Subspace n p q = ⊥ := by rw [k3Subspace, if_neg h]

/-! ### The K3 package and its Picard lattice

For an **algebraic** K3 surface the Hodge conjecture is a theorem: `h^{1,1} = 20 = \mathrm{rank} Pic`,
so every rational `(1,1)` class is a cycle class.  The package below has that shape exactly:

* `b_2 = 22` (`cohomology_q 2 = ℚ^22`),
* `h^{1,1} = 20` (the summand is the lattice with the last two coordinates zero),
* cycle images spanning **the same** 20-dimensional lattice,
* so the containment is `ℚ^20 ≤ ℚ^20` with both sides genuinely 20-dimensional.

That is the first model in this PR whose Hodge conjecture holds **without** either side being `⊥` or
`⊤`: `modelData` was vacuous above degree zero, `mixedData` failed the conjecture, and
`finite_rational_hodge_data` spanned everything. -/

/-- Complexification ℚ^22 → ℂ^22. -/
noncomputable def ext22 : (Fin 22 → ℚ) →ₗ[ℚ] (Fin 22 → ℂ) where
  toFun v i := algebraMap ℚ ℂ (v i)
  map_add' := by intro a b; funext i; simp
  map_smul' := by intro c a; funext i; simp [Algebra.smul_def]

/-- The Picard lattice: the last two coordinates vanish, leaving 20 free coordinates. -/
def picardQ : Submodule ℚ (Fin 22 → ℚ) where
  carrier := {v | v 20 = 0 ∧ v 21 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by simp [ha.1], by simp [ha.2]⟩

/-- Its complex form. -/
def picardC : Submodule ℂ (Fin 22 → ℂ) where
  carrier := {v | v 20 = 0 ∧ v 21 = 0}
  zero_mem' := ⟨rfl, rfl⟩
  add_mem' := by
    intro a b ha hb
    exact ⟨by simp [ha.1, hb.1], by simp [ha.2, hb.2]⟩
  smul_mem' := by
    intro c a ha
    exact ⟨by simp [ha.1], by simp [ha.2]⟩

/-- **The link that makes the model work.**  Complexifying then restricting gives back exactly the
rational lattice, so a cycle map landing in `picardC` has `ℚ`-class space exactly `picardQ`. -/
theorem comap_picardC_eq : Submodule.comap ext22 (picardC.restrictScalars ℚ) = picardQ := by
  ext v
  simp only [Submodule.mem_comap, picardQ, picardC, ext22]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(algebraMap ℚ ℂ).injective (by simpa using h1),
      (algebraMap ℚ ℂ).injective (by simpa using h2)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨by simp [h1], by simp [h2]⟩

/-- **The K3 package.**  Degree-2 cohomology is 22-dimensional; the only Hodge summand is the
20-dimensional Picard lattice in `H^{1,1}`; cycles span exactly that lattice.

The cycle carrier is `Fin 20 → ℚ` in every degree (uniform, to keep the structure well-typed); the
class map is the embedding in degree 1 and zero elsewhere. -/
noncomputable def k3Data (X : SmoothProjectiveVariety ℂ) : HodgeData X where
  cohomology_q := fun _ => Fin 22 → ℚ
  cohomology_q_add := fun _ => inferInstance
  cohomology_q_module := fun _ => inferInstance
  cohomology_c := fun _ => Fin 22 → ℂ
  cohomology_c_add := fun _ => inferInstance
  cohomology_c_module_c := fun _ => inferInstance
  cohomology_c_module_q := fun _ => inferInstance
  cohomology_c_is_scalar_tower := fun _ => inferInstance
  extension_of_scalars_qc := fun _ => ext22
  hodge_subspace := fun n p q => if p = 1 ∧ q = 1 ∧ n = 2 then picardC else ⊥
  algebraic_cycle := fun _ => Fin 20 → ℚ
  closed_analytic_subspace := fun _ => Fin 20 → ℚ
  algebraic_cycle_codimension := fun p _ => p
  algebraic_cycle_codimension_eq := fun _ _ => rfl
  closed_analytic_subspace_codimension := fun p _ => p
  closed_analytic_subspace_codimension_eq := fun _ _ => rfl
  chow_equiv := fun _ => Equiv.refl (Fin 20 → ℚ)
  cycle_class := fun p Z => if p = 1 then padQ Z else 0
  cycle_class_is_pp := by
    intro p Z
    by_cases hp : p = 1
    · subst hp
      show ext22 (padQ Z) ∈ picardC
      refine ⟨?_, ?_⟩
      · simp [ext22, padQ]
      · simp [ext22, padQ]
    · have hne : ¬ (p = 1 ∧ p = 1 ∧ 2 * p = 2) := by
        rintro ⟨h1, -, -⟩
        exact hp h1
      rw [if_neg hp]
      rw [show (if p = 1 ∧ p = 1 ∧ 2 * p = 2 then picardC else (⊥ : Submodule ℂ (Fin 22 → ℂ)))
          = ⊥ from by rw [if_neg hne]]
      have hz : ext22 (0 : Fin 22 → ℚ) = (0 : Fin 22 → ℂ) := map_zero _
      rw [hz]
      exact Submodule.zero_mem _

/-- The class space in degree 1 is exactly the Picard lattice -- **20-dimensional**, neither `⊥` nor
`⊤`. -/
theorem k3Data_hodge_class_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_class 1 = picardQ := by
  rw [HodgeData.hodge_class]
  have hsub : (k3Data X).hodge_subspace (2 * 1) 1 1 = picardC := by
    show (if (1 = 1 ∧ 1 = 1 ∧ 2 * 1 = 2) then picardC else (⊥ : Submodule ℂ (Fin 22 → ℂ))) = picardC
    rw [if_pos ⟨rfl, rfl, rfl⟩]
  rw [hsub]
  exact comap_picardC_eq

/-- The cycle span in degree 1 is the same lattice. -/
theorem k3Data_algebraic_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).algebraic_cohomology 1 = picardQ := by
  rw [HodgeData.algebraic_cohomology]
  have hrange : ((k3Data X).cycle_class 1) = (fun Z : Fin 20 → ℚ => padQ Z) := by
    funext Z
    show (if 1 = 1 then padQ Z else (0 : Fin 22 → ℚ)) = padQ Z
    rw [if_pos rfl]
  rw [show ((k3Data X).cycle_class 1) = (fun Z : Fin 20 → ℚ => padQ Z) from hrange]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]
    rintro _ ⟨Z, rfl⟩
    exact ⟨by simp [padQ], by simp [padQ]⟩
  · intro v hv
    refine Submodule.subset_span ⟨fun j => v ⟨j, by omega⟩, ?_⟩
    funext i
    by_cases h : (i : ℕ) < 20
    · simp [padQ, h]
    · have h20 : (i : ℕ) = 20 ∨ (i : ℕ) = 21 := by
        have := i.isLt
        omega
      have hzi : v i = 0 := by
        rcases h20 with h' | h'
        · have hfin : i = (20 : Fin 22) := Fin.ext h'
          rw [hfin]; exact hv.1
        · have hfin : i = (21 : Fin 22) := Fin.ext h'
          rw [hfin]; exact hv.2
      simp [padQ, h, hzi]

/-- **The containment is `ℚ^20 ≤ ℚ^20`** with both sides genuinely 20-dimensional. -/
theorem k3Data_conjecture_one (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_class 1 ≤ (k3Data X).algebraic_cohomology 1 := by
  rw [k3Data_hodge_class_one X, k3Data_algebraic_one X]

/-- A concrete nonzero Picard vector: 1 in the first coordinate, 0 elsewhere. -/
noncomputable def picVec : Fin 22 → ℚ := fun i => if (i : ℕ) = 0 then 1 else 0

theorem picVec_mem : picVec ∈ picardQ := by
  refine ⟨?_, ?_⟩
  · show (if ((20 : Fin 22) : ℕ) = 0 then (1 : ℚ) else 0) = 0
    simp
  · show (if ((21 : Fin 22) : ℕ) = 0 then (1 : ℚ) else 0) = 0
    simp

theorem picVec_ne_zero : picVec ≠ 0 := by
  intro h
  have := congrFun h (0 : Fin 22)
  simp [picVec] at this

/-- A vector outside the Picard lattice: nonzero in coordinate 20. -/
def tailVec : Fin 22 → ℚ := fun i => if (i : ℕ) = 20 then 1 else 0

theorem tailVec_not_mem : tailVec ∉ picardQ := by
  intro h
  have := h.1
  simp [tailVec] at this

theorem picardQ_ne_bot : picardQ ≠ ⊥ := by
  intro h
  have hmem : picVec ∈ (⊥ : Submodule ℚ (Fin 22 → ℚ)) := h ▸ picVec_mem
  rw [Submodule.mem_bot] at hmem
  exact picVec_ne_zero hmem

theorem picardQ_ne_top : picardQ ≠ ⊤ := by
  intro h
  have hmem : tailVec ∈ picardQ := h ▸ Submodule.mem_top
  exact tailVec_not_mem hmem

/-- **The anchor holds with real content.**  The class space is exactly the Picard lattice: not
`⊥`, not `⊤`, and the containment holds. -/
theorem k3Data_has_content (X : SmoothProjectiveVariety ℂ) :
    (k3Data X).hodge_class 1 = picardQ ∧ (k3Data X).hodge_class 1 ≠ ⊥ ∧
      (k3Data X).hodge_class 1 ≠ ⊤ ∧
      (k3Data X).hodge_class 1 ≤ (k3Data X).algebraic_cohomology 1 := by
  refine ⟨k3Data_hodge_class_one X, ?_, ?_, k3Data_conjecture_one X⟩
  · rw [k3Data_hodge_class_one X]; exact picardQ_ne_bot
  · rw [k3Data_hodge_class_one X]; exact picardQ_ne_top

end Tests.Hodge.K3Shape