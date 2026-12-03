import Tests.Hodge.ClayOverstrength
import Tests.Hodge.SummandSizeGap
import Tests.Hodge.ProperModel

/-!
# "Some positive degree is proper" does not repair the interface, at the data level

`InflationInvariance.lean` proves a repair cannot be structural; `ClayOverstrength.lean` proves the
anchored target is a full-span demand.  The natural numerical candidate is

`∃ X p, 1 ≤ p ∧ hodge_class p ≠ ⊤`,

the shadow of "some rational class is transcendental" (K3: `b₂ = 22`, Picard rank 20).

`mixedData` shows why that candidate is not enough: it satisfies the candidate (degree `1` is proper)
while still being **full** in degree `2`, so the Clay containment there demands full cycle span and
fails.  Formally:

* `mixedData_proper_and_full` -- degree `1` is `⊥` and degree `2` is `⊤`, in one package.
* `mixedData_satisfies_properness` -- the existence-style candidate holds.
* `mixedData_not_hodgeConjecture` -- yet the conjecture fails there, because degree-`2` cycle classes
  span only the line `ℚ · e₀` (`span_e0_ne_top`, with `e₁` as the explicit witness).
* `mixedData_coherent` / `mixedData_disjoint` -- and the package is an admissible `HodgeData`,
  satisfying the structural anchors.

So the candidate can be satisfied while the over-strength demand survives at another degree.  A
repair needs a **per-degree dimension bound** (`dim H^{p,p} = h^{p,p}` at every `p`), which the
interface cannot state because it carries no dimension data.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.PropernessNotEnough

universe u1 u2 u3

/-! ### A generic tool: filtrations with only bottom summands

Everything below works with the abstract per-degree type `d.cohomology_c n`, so the reasoning has to
stay inside `d.hodge_subspace` rather than rewriting the ambient module. -/

/-- If every summand contributing to the degree-`n`, level-`p` filtration is `⊥`, so is the filtration. -/
theorem filtration_eq_bot_of_all_bot {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (n p : ℕ)
    (h : ∀ a : ℕ, p ≤ a → a ≤ n → d.hodge_subspace n a (n - a) = ⊥) :
    d.hodge_filtration n p = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [HodgeData.hodge_filtration]
  exact iSup_le fun a => iSup_le fun ha => iSup_le fun han => le_of_eq (h a ha han)

/-- If one contributing summand is `⊤`, so is the filtration. -/
theorem filtration_eq_top_of_mem_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (n p a : ℕ) (ha : p ≤ a) (han : a ≤ n)
    (h : d.hodge_subspace n a (n - a) = ⊤) : d.hodge_filtration n p = ⊤ := by
  refine le_antisymm le_top ?_
  refine le_trans (le_of_eq h.symm) ?_
  exact HodgeData.hodge_subspace_le_hodge_filtration d n p a ha han

/-! ### The mixed package

Two-dimensional cohomology in every degree; the only nonzero Hodge summand is `H^{2,2} ⊂ H^4`. -/

noncomputable def mixedSubspace (n p q : ℕ) : Submodule ℂ (Fin 2 → ℂ) :=
  if p = 2 ∧ q = 2 ∧ n = 4 then ⊤ else ⊥

theorem mixedSubspace_four : mixedSubspace 4 2 2 = ⊤ := by
  rw [mixedSubspace, if_pos ⟨rfl, rfl, rfl⟩]

theorem mixedSubspace_bot_of_ne {n p q : ℕ}
    (h : ¬ (p = 2 ∧ q = 2 ∧ n = 4)) : mixedSubspace n p q = ⊥ := by
  rw [mixedSubspace, if_neg h]

/-- The reference vector: degree-`2` cycle classes are its multiples. -/
def e0 : Fin 2 → ℚ := fun i => if i = 0 then 1 else 0

/-- The vector that is *not* a degree-`2` cycle class. -/
def e1 : Fin 2 → ℚ := fun i => if i = 1 then 1 else 0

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
      rw [if_pos rfl, mixedSubspace_four]
      exact Submodule.mem_top
    · have hne : ¬ (p = 2 ∧ p = 2 ∧ 2 * p = 4) := by
        rintro ⟨h1, -, -⟩
        exact hp h1
      rw [if_neg hp, mixedSubspace_bot_of_ne hne, map_zero]
      exact Submodule.zero_mem _

theorem mixedData_subspace (X : SmoothProjectiveVariety ℂ) (n p q : ℕ) :
    (mixedData X).hodge_subspace n p q = mixedSubspace n p q := rfl

theorem mixedData_extension_injective (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Function.Injective ((mixedData X).extension_of_scalars_qc n) := by
  intro a b hab
  have h : (rational_vector_extension 2) a = (rational_vector_extension 2) b := hab
  funext i
  have hi : (algebraMap ℚ ℂ) (a i) = (algebraMap ℚ ℂ) (b i) := congrFun h i
  exact (algebraMap ℚ ℂ).injective hi

/-! ### The substantive results -/

/-- In degree `1` the `(1,1)` summand sits in degree `2`, which the mixed decomposition leaves `⊥`, so
the degree-`1` Hodge class space is `⊥`: the package is **proper** there. -/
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

/-- **Proper and full at once.**  Degree `1` is `⊥` and degree `2` is `⊤` in the same package. -/
theorem mixedData_proper_and_full (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).hodge_class 1 = ⊥ ∧ (mixedData X).hodge_class 2 = ⊤ :=
  ⟨mixedData_hodge_class_one_bot X, mixedData_hodge_class_two_top X⟩

/-- Degree-`2` cycle classes are all `e₀`. -/
theorem mixedData_cycle_class_two (X : SmoothProjectiveVariety ℂ)
    (Z : (mixedData X).algebraic_cycle 2) :
    (mixedData X).cycle_class 2 Z = e0 := by
  show (if (2 : ℕ) = 2 then e0 else 0) = e0
  rw [if_pos rfl]

/-- The line spanned by `e₀` is proper: `e₁` is not on it. -/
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

/-- **Degree `2` is not full.**  Its algebraic cohomology is the line `ℚ · e₀`. -/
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

/-- **The conjecture fails at this package**: degree `2` is full but its cycle classes only span
`ℚ · e₀`. -/
theorem mixedData_not_hodgeConjecture (X : SmoothProjectiveVariety ℂ) :
    ¬ _root_.MillenniumHodge.HodgeConjecture X (mixedData X) := by
  intro hc
  exact mixedData_algebraic_two_ne_top X (top_le_iff.mp (by
    rw [← mixedData_hodge_class_two_top X]
    exact hc 2))

/-- The package **satisfies the existence-style properness candidate**. -/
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

/-- Disjointness of the mixed decomposition: at most one summand per degree is nonzero. -/
theorem mixedData_disjoint (X : SmoothProjectiveVariety ℂ) :
    ∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (mixedData X).hodge_subspace n p q ⊓ (mixedData X).hodge_subspace n p' q' = ⊥ := by
  intro n p q p' q' _hpq _hpq' hne
  show mixedSubspace n p q ⊓ mixedSubspace n p' q' = ⊥
  rw [mixedSubspace, mixedSubspace]
  by_cases hA : p = 2 ∧ q = 2 ∧ n = 4
  · by_cases hB : p' = 2 ∧ q' = 2 ∧ n = 4
    · exact absurd (Prod.ext (hA.1.trans hB.1.symm) (hA.2.1.trans hB.2.1.symm)) hne
    · rw [if_pos hA, if_neg hB, top_inf_eq]
  · rw [if_neg hA, bot_inf_eq]
/-! ### The class and filtration spaces, as closed formulas -/

/-! ### Coherence

`HodgeDataCoherence` needs the class space and the filtration space to agree in every degree.  Both
are `⊤` exactly at `p = 2`, which the two generic filtration lemmas make routine. -/

/-- The filtration in degree `2p` is `⊥` whenever `p ≠ 2`: every contributing summand is `⊥`. -/
theorem mixedData_filtration_bot {X : SmoothProjectiveVariety ℂ} {p : ℕ} (hp : p ≠ 2) :
    (mixedData X).hodge_filtration (2 * p) p = ⊥ := by
  refine filtration_eq_bot_of_all_bot (mixedData X) (2 * p) p ?_
  intro a ha han
  have hnot : ¬ (a = 2 ∧ 2 * p - a = 2 ∧ 2 * p = 4) := by
    rintro ⟨h1, -, h3⟩
    have : p = 2 := by omega
    exact hp this
  rw [mixedData_subspace, mixedSubspace, if_neg hnot]
  rfl

/-- The filtration in degree `4`, level `2` is `⊤`: the `H^{2,2}` summand contributes. -/
theorem mixedData_filtration_two_top (X : SmoothProjectiveVariety ℂ) :
    (mixedData X).hodge_filtration 4 2 = ⊤ :=
  filtration_eq_top_of_mem_top (mixedData X) 4 2 2 le_rfl (by omega) mixedSubspace_four

/-- The filtration class space is `⊤` exactly at `p = 2`, matching the Hodge class space. -/
theorem mixedData_class_filtration_formula (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (mixedData X).hodge_class_filtration p = if p = 2 then ⊤ else ⊥ := by
  by_cases h : p = 2
  · subst h
    rw [if_pos rfl, HodgeData.hodge_class_filtration, mixedData_filtration_two_top X,
      Submodule.restrictScalars_top, Submodule.comap_top]
  · rw [if_neg h, HodgeData.hodge_class_filtration, mixedData_filtration_bot h,
      Submodule.restrictScalars_bot, Submodule.comap_bot]
    exact LinearMap.ker_eq_bot.mpr (mixedData_extension_injective X (2 * p))

/-- The Hodge class space is `⊤` exactly at `p = 2`. -/
theorem mixedData_hodge_class_formula (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (mixedData X).hodge_class p = if p = 2 then ⊤ else ⊥ := by
  by_cases h : p = 2
  · subst h
    rw [if_pos rfl]
    exact mixedData_hodge_class_two_top X
  · rw [if_neg h]
    refine Eq.trans ?_ rfl
    have hc : ¬ (p = 2 ∧ p = 2 ∧ 2 * p = 4) := by
      rintro ⟨h1, -, -⟩
      exact h h1
    have hs : (mixedData X).hodge_subspace (2 * p) p p = ⊥ := by
      rw [mixedData_subspace]
      exact mixedSubspace_bot_of_ne hc
    exact ProperModel.hodge_class_eq_bot_of_summand_bot (mixedData X) p hs
      (mixedData_extension_injective X (2 * p))

/-- **Coherence.**  The class space and the filtration space are both `⊤` at `p = 2` and both `⊥`
elsewhere, so they agree in every degree. -/
theorem mixedData_coherent (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (mixedData X) := by
  refine ⟨?_, ?_⟩
  · intro n p q hdeg
    have hc : ¬ (p = 2 ∧ q = 2 ∧ n = 4) := by
      rintro ⟨h1, h2, hn⟩
      subst h1
      subst h2
      exact hdeg (by omega)
    rw [mixedData_subspace, mixedSubspace_bot_of_ne hc]
    rfl
  · intro p
    rw [mixedData_hodge_class_formula, mixedData_class_filtration_formula]
/-! ### Consequence

`mixedData` now satisfies **every structural anchor** -- coherence, the spanning condition, pairwise
disjointness -- and **is proper in degree `1`** while being **full in degree `2`** and failing the
conjecture there.  So an existence-style properness anchor does not repair the interface: the
over-strength demand survives at another degree.

What would repair it is a per-degree dimension bound (`dim H^{p,p} = h^{p,p}` at every `p`), which
the interface cannot state because it carries no dimension data.  `ModelZoo.lean` records that the
two properties are independent, and `ProperModel.lean` supplies a package that is proper *and*
coherent. -/

end Tests.Hodge.PropernessNotEnough