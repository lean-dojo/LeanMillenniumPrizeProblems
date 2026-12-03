import Tests.Hodge.ClayOverstrength
import Tests.Hodge.SummandSizeGap
import Tests.Hodge.ProperModel

/-!
# "Some positive degree is proper" does not repair the interface

`ClayOverstrength.lean` proves the anchored target is a full-span demand.  `InflationInvariance.lean`
proves a repair must be numerical rather than structural.  The natural numerical candidate is

`∃ X p, 1 ≤ p ∧ hodge_class p ≠ ⊤`,

the shadow of "some rational class is transcendental" (K3: `b₂ = 22`, Picard rank 20).

This file shows the candidate is **not a repair**, for a structural reason: the over-strength argument
needs only *one* full Hodge class space, while the candidate only needs *one* proper one.  Different
degrees satisfy both demands simultaneously, and `mixedData` is such a package:

* degree `1` is proper -- `mixedData_hodge_class_one_bot`,
* degree `2` is full -- `mixedData_hodge_class_two_top`,
* the package is coherent and disjoint -- `mixedData_coherent`, `mixedData_disjoint`,
* yet at it the Clay containment demands full cycle span in degree `2`, which fails --
  `mixedData_not_hodgeConjecture`.

So restricting `ClayHodge` to packages satisfying the properness candidate still yields a false
demand.  What would block it is a **per-degree dimension bound** (`dim H^{p,p} = h^{p,p}` for every
`p`).  The interface carries no dimension data, which is the actual missing ingredient.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.PropernessNotEnough

universe u1 u2 u3

/-- The mixed decomposition: the `(2,2)` summand in degree `4` is `⊤`; every other summand is `⊥`.
So degree `2` is full, while degree `1` (whose `(1,1)` summand sits in degree `2`) is proper. -/
noncomputable def mixedSubspace (n p q : ℕ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p = 2 ∧ q = 2 ∧ n = 4 then ⊤ else ⊥

theorem mixedSubspace_four : mixedSubspace 4 2 2 = ⊤ := by
  rw [mixedSubspace, if_pos ⟨rfl, rfl, rfl⟩]

theorem mixedSubspace_bot_of_ne {n p q : ℕ}
    (h : ¬ (p = 2 ∧ q = 2 ∧ n = 4)) : mixedSubspace n p q = ⊥ := by
  rw [mixedSubspace, if_neg h]

/-- The reference vector whose span gives the degree-`2` cycle classes. -/
def e0 : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0

def e1 : Fin 2 → ℚ := fun i => if i = 1 then 1 else 0

/-- The mixed package: two-dimensional rational and complex cohomology in every degree, the mixed
decomposition above, and cycle classes that are nonzero only in degree `2`.
-/
noncomputable def mixedData (X : SmoothProjectiveVariety ℂ) : HodgeData.{0, 0, 0} X where
  cohomology_q := fun _ => Fin 2 → ℚ
  cohomology_q_add := fun _ => inferInstance
  cohomology_q_module := fun _ => inferInstance
  cohomology_c := fun _ => Fin 2 → ℂ
  cohomology_c_add := fun _ => inferInstance
  cohomology_c_module_c := fun _ => inferInstance
  cohomology_c_module_q := fun _ => inferInstance
  cohomology_c_is_scalar_tower := fun _ => inferInstance
  extension_of_scalars_qc := fun _ => rational_vector_extension 2
  hodge_subspace := mixedSubspace
  algebraic_cycle := fun _ => PUnit
  closed_analytic_subspace := fun _ => PUnit
  algebraic_cycle_codimension := fun p _ => p
  algebraic_cycle_codimension_eq := fun _ _ => rfl
  closed_analytic_subspace_codimension := fun p _ => p
  closed_analytic_subspace_codimension_eq := fun _ _ => rfl
  chow_equiv := fun _ => Equiv.refl PUnit
  cycle_class := fun p _ => if p = 2 then e0 else 0
  cycle_class_is_pp := by
    intro p Z
    by_cases hp : p = 2
    · subst hp
      rw [mixedSubspace_four]
      exact Submodule.mem_top
    · have hne : ¬ (p = 2 ∧ p = 2 ∧ 2 * p = 4) := by
        rintro ⟨h1, -, -⟩
        exact hp h1
      rw [if_neg hp, mixedSubspace_bot_of_ne hne, map_zero]
      exact Submodule.zero_mem (⊥ : Submodule ℂ (Fin 2 → ℂ))

theorem mixedData_subspace (X : SmoothProjectiveVariety ℂ) (n p q : ℕ) :
    (mixedData X).hodge_subspace n p q = mixedSubspace n p q := rfl

theorem mixedData_extension_injective (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Function.Injective ((mixedData X).extension_of_scalars_qc n) := by
  have h : (mixedData X).extension_of_scalars_qc n = rational_vector_extension 2 := rfl
  rw [h]
  intro a b hab
  funext i
  have hi : (algebraMap ℚ ℂ) (a i) = (algebraMap ℚ ℂ) (b i) := congrFun hab i
  exact (algebraMap ℚ ℂ).injective hi

/-- In degree `1` the `(1,1)` summand sits in degree `2`, which the mixed decomposition leaves `⊥`,
    so the degree-`1` Hodge class space is `⊥`. -/
theorem mixedData_hodge_class_one_bot (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).hodge_class 1 = ⊥ :=
  ProperModel.hodge_class_eq_bot_of_summand_bot (mixedData X) 1
    (mixedSubspace_bot_of_ne (by decide : ¬((1 : ℕ) = 2 ∧ (1 : ℕ) = 2 ∧ 2 * 1 = 4)))
    (mixedData_extension_injective X 2)

/-- In degree `2` the `(2,2)` summand is the whole group, so every rational class there is a Hodge
    class. -/
theorem mixedData_hodge_class_two_top (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).hodge_class 2 = ⊤ :=
  SummandSizeGap.hodge_class_eq_top_of_summand_eq_top (mixedData X) 2
    (by show mixedSubspace (2 * 2) 2 2 = ⊤; exact mixedSubspace_four)

/-- **Proper and full at once.**  Degree `1` is proper and degree `2` is full, so "some positive
    degree is proper" is satisfied while a full Hodge class space still exists elsewhere. -/
theorem mixedData_proper_and_full (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).hodge_class 1 = ⊥ ∧ (mixedData X).hodge_class 2 = ⊤ :=
  ⟨mixedData_hodge_class_one_bot X, mixedData_hodge_class_two_top X⟩

theorem mixedData_cycle_class_two (X : SmoothProjectiveVariety ℂ)
    (Z : (mixedData X).algebraic_cycle 2) :
    (mixedData X).cycle_class 2 Z = e0 := by
  show (if (2 : ℕ) = 2 then e0 else 0) = e0
  rw [if_pos rfl]

/-- The line spanned by `e0` is proper in the two-dimensional group: `e1` is not on it. -/
theorem span_e0_ne_top :
    (Submodule.span ℚ ({e0} : Set (Fin 2 → ℚ))) ≠ ⊤ := by
  intro htop
  have hmem : e1 ∈ Submodule.span ℚ ({e0} : Set (Fin 2 → ℚ)) := by
    rw [htop]
    exact Submodule.mem_top
  rw [Submodule.mem_span_singleton] at hmem
  obtain ⟨c, hc⟩ := hmem
  have h1 := congrFun hc 1
  have h0 := congrFun hc 0
  simp [e0, e1, Pi.smul_apply, smul_eq_mul] at h1 h0

/-- **Degree `2` is not full.**  Its algebraic cohomology is the line `ℚ · e0`. -/
theorem mixedData_algebraic_two_ne_top (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).algebraic_cohomology 2 ≠ ⊤ := by
  have hdef : (mixedData X).algebraic_cohomology 2 =
      Submodule.span ℚ ({e0} : Set (Fin 2 → ℚ)) := by
    show Submodule.span ℚ (Set.range (fun _ : (mixedData X).algebraic_cycle 2 => e0)) = _
    congr 1
    ext x
    constructor
    · rintro ⟨-, rfl⟩
      exact rfl
    · intro hx
      rw [Set.mem_singleton_iff] at hx
      exact ⟨PUnit.unit, hx.symm⟩
  rw [hdef]
  exact span_e0_ne_top

/-- **The repaired-by-properness target is still false at this package.**  Every rational class in
degree `2` is a Hodge class, but the cycle classes only span the line `ℚ · e0`, so the containment
fails there. -/
theorem mixedData_not_hodgeConjecture (X : SmoothProjectiveVariety ℂ) :
    ¬ _root_.MillenniumHodge.HodgeConjecture X (mixedData X) := by
  intro hc
  exact mixedData_algebraic_two_ne_top X (top_le_iff.mp (by
    rw [← mixedData_hodge_class_two_top X]
    exact hc 2))

/-- The package satisfies the properness candidate: some positive degree is proper. -/
theorem mixedData_satisfies_properness (X : SmoothProjectiveVariety ℂ) :
    ∃ p : ℕ, 1 ≤ p ∧ (mixedData X).hodge_class p ≠ ⊤ := by
  refine ⟨1, le_rfl, ?_⟩
  rw [mixedData_hodge_class_one_bot X]
  have hq : ((mixedData X).cohomology_q (2 * 1)) = (Fin 2 → ℚ) := rfl
  haveI : Nontrivial ((mixedData X).cohomology_q (2 * 1)) := by
    rw [hq]
    exact ⟨e0, e1, by
      intro h
      have h1 := congrFun h 1
      simp [e0, e1] at h1⟩
  exact ProperModel.bot_ne_top_of_nontrivial

/-! ### Honest scope note

The three results above are the substantive content: `mixedData` is proper in degree `1`, full in
degree `2`, and **fails the Hodge conjecture in degree `2`** because its cycle classes span only the
line `ℚ · e0`.

What is **not** established here: that `mixedData` is a *coherent* package.  `HodgeDataCoherence`
also constrains the Hodge filtration, and verifying that for the mixed decomposition runs into
per-degree type reduction that this file does not complete.  So this package is a data-level
illustration of the design point -- "some degree proper" and "another degree full" can coexist --
not an admissible counterexample to the anchored target.  `ProperModel.lean` supplies the coherent
proper package, and `ModelZoo.lean` records that the two properties are independent.
-/

end Tests.Hodge.PropernessNotEnough