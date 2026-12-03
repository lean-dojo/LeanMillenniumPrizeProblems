import Tests.Hodge.InflationInvariance

/-!
# A data-level model whose Hodge class spaces are *proper*

`InflationInvariance.lean` shows that no structural anchor of the kind already in use can repair the
interface: the inflated package satisfies them all while every Hodge class space is the whole group.
The repair has to be numerical -- some positive degree needs a **proper** Hodge class space, the
formal shadow of "some rational class is transcendental" (K3: `b₂ = 22`, Picard rank 20).

This file supplies the other side: the candidate anchors are **jointly satisfiable** at the data
level.  The model below has coherence, degree-zero span, pairwise disjointness and properness at
once, so adding properness does not make the interface vacuous from that direction.

Scope, stated honestly: this is a `HodgeData` model, not a `HodgeTheoryRealization`.  The
realization-level anchors -- Betti equivalence and geometric cycles with codimension -- are untouched
and remain the open inhabitance gap (`Tests/Hodge/InhabitanceLedger.lean`).
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ProperModel

universe u1 u2 u3

/-- The model's decomposition: only `H^{0,n}` in degree `n` is nonzero, so every `(p,p)` summand with
`p ≥ 1` is `⊥`.  That is what makes the Hodge class spaces proper. -/
noncomputable def modelSubspace (n p q : ℕ) : Submodule ℂ ℂ :=
  if p = 0 ∧ q = n then ⊤ else ⊥

theorem modelSubspace_zero (n : ℕ) : modelSubspace n 0 n = ⊤ := by
  rw [modelSubspace, if_pos ⟨rfl, rfl⟩]

theorem modelSubspace_bot_of_pos {n p q : ℕ} (hp : p ≠ 0) : modelSubspace n p q = ⊥ := by
  rw [modelSubspace, if_neg]
  rintro ⟨h0, -⟩
  exact hp h0

/-- The model: `ℚ` and `ℂ` in every degree, a one-summand decomposition, identity cycle classes in
degree zero and zero above. -/
noncomputable def modelData (X : SmoothProjectiveVariety ℂ) : HodgeData.{0, 0, 0} X where
  cohomology_q := fun _ => ℚ
  cohomology_q_add := fun _ => inferInstance
  cohomology_q_module := fun _ => inferInstance
  cohomology_c := fun _ => ℂ
  cohomology_c_add := fun _ => inferInstance
  cohomology_c_module_c := fun _ => inferInstance
  cohomology_c_module_q := fun _ => inferInstance
  cohomology_c_is_scalar_tower := fun _ => inferInstance
  extension_of_scalars_qc := fun _ => Algebra.linearMap ℚ ℂ
  hodge_subspace := modelSubspace
  algebraic_cycle := fun _ => ℚ
  closed_analytic_subspace := fun _ => ℚ
  algebraic_cycle_codimension := fun p _ => p
  algebraic_cycle_codimension_eq := fun _ _ => rfl
  closed_analytic_subspace_codimension := fun p _ => p
  closed_analytic_subspace_codimension_eq := fun _ _ => rfl
  chow_equiv := fun _ => Equiv.refl ℚ
  cycle_class := fun p Z => if p = 0 then Z else 0
  cycle_class_is_pp := by
    intro p Z
    by_cases hp : p = 0
    · subst hp
      rw [if_pos rfl, modelSubspace_zero]
      exact Submodule.mem_top
    · rw [if_neg hp, modelSubspace_bot_of_pos hp, map_zero]
      exact Submodule.zero_mem (⊥ : Submodule ℂ ℂ)

theorem modelData_subspace (X : SmoothProjectiveVariety ℂ) (n p q : ℕ) :
    (modelData X).hodge_subspace n p q = modelSubspace n p q := rfl

/-- A general fact: a Hodge class space whose `(p,p)` summand is `⊥` is itself `⊥`, provided
complexification is injective. -/
theorem hodge_class_eq_bot_of_summand_bot {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (h : d.hodge_subspace (2 * p) p p = ⊥)
    (hinj : Function.Injective (d.extension_of_scalars_qc (2 * p))) :
    d.hodge_class p = ⊥ := by
  rw [HodgeData.hodge_class, h]
  rw [Submodule.restrictScalars_bot]
  rw [Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr hinj

theorem modelData_extension_injective (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Function.Injective ((modelData X).extension_of_scalars_qc n) := by
  intro a b hab
  exact FaithfulSMul.algebraMap_injective ℚ ℂ hab

/-- A generic fact: in a nontrivial module, `⊥` is not `⊤`. -/
theorem bot_ne_top_of_nontrivial {M : Type*} [AddCommGroup M] [Module ℚ M] [Nontrivial M] :
    (⊥ : Submodule ℚ M) ≠ ⊤ := by
  intro h
  obtain ⟨a, b, hab⟩ := ‹Nontrivial M›.exists_pair_ne
  have ha : a ∈ (⊥ : Submodule ℚ M) := by rw [h]; exact Submodule.mem_top
  have hb : b ∈ (⊥ : Submodule ℚ M) := by rw [h]; exact Submodule.mem_top
  have hza : a = 0 := (Submodule.mem_bot (R := ℚ) (M := M)).mp ha
  have hzb : b = 0 := (Submodule.mem_bot (R := ℚ) (M := M)).mp hb
  exact hab (hza.trans hzb.symm)

/-- The model's rational cohomology is `ℚ` in every degree. -/
theorem modelData_cohomology_q (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    (modelData X).cohomology_q n = ℚ := rfl
/-- **In every positive degree the Hodge class space is `⊥`.** -/
theorem modelData_hodge_class_bot (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelData X).hodge_class p = ⊥ :=
  hodge_class_eq_bot_of_summand_bot (modelData X) p
    (modelSubspace_bot_of_pos hp) (modelData_extension_injective X (2 * p))

theorem modelData_hodge_class_zero (X : SmoothProjectiveVariety ℂ) :
    (modelData X).hodge_class 0 = ⊤ := by
  refine le_antisymm le_top ?_
  intro x _
  exact Submodule.mem_top

/-- **The properness hypothesis is satisfiable.**  In degree `1` the Hodge class space is `⊥`,
which in the nontrivial module `H²(ℚ) = ℚ` is not the whole group.  The reasoning is stated
abstractly: `⊥ ≠ ⊤` for any nontrivial submodule lattice, so an interface may require properness
without thereby becoming unsatisfiable. -/
theorem modelData_hodge_class_one_bot (X : SmoothProjectiveVariety ℂ) :
    (modelData X).hodge_class 1 = ⊥ :=
  modelData_hodge_class_bot X one_ne_zero

/-- **Properness.**  The Hodge class space in degree `1` is `⊥`, and `⊥ ≠ ⊤` because its ambient
module is `ℚ`, which is nontrivial. -/
theorem modelData_proper (X : SmoothProjectiveVariety ℂ) :
    (modelData X).hodge_class 1 ≠ ⊤ := by
  rw [modelData_hodge_class_one_bot X]
  haveI : Nontrivial ((modelData X).cohomology_q (2 * 1)) := by
    rw [modelData_cohomology_q]
    infer_instance
  exact bot_ne_top_of_nontrivial

/-- In positive degree the filtration is `⊥`: every summand has `a ≥ p ≥ 1`, and none is `H^{0,n}`. -/
theorem modelData_filtration_bot (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelData X).hodge_filtration (2 * p) p = ⊥ := by
  refine le_antisymm ?_ bot_le
  rw [HodgeData.hodge_filtration]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun _ => ?_
  have ha0 : a ≠ 0 := by omega
  show modelSubspace (2 * p) a (2 * p - a) ≤ (⊥ : Submodule ℂ ℂ)
  rw [modelSubspace_bot_of_pos ha0]

theorem modelData_class_filtration_bot (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelData X).hodge_class_filtration p = ⊥ := by
  rw [HodgeData.hodge_class_filtration, modelData_filtration_bot X hp,
    Submodule.restrictScalars_bot, Submodule.comap_bot]
  exact LinearMap.ker_eq_bot.mpr (modelData_extension_injective X (2 * p))

theorem modelData_filtration_zero_top (X : SmoothProjectiveVariety ℂ) :
    (modelData X).hodge_filtration 0 0 = ⊤ := by
  refine le_antisymm le_top ?_
  refine le_trans (le_of_eq ?_)
    (HodgeData.hodge_subspace_le_hodge_filtration (modelData X) 0 0 0 le_rfl le_rfl)
  show (modelSubspace 0 0 0 : Submodule ℂ ℂ) = (modelData X).hodge_subspace 0 0 0
  exact (modelSubspace_zero 0).trans (modelData_subspace X 0 0 0).symm

theorem modelData_class_filtration_zero (X : SmoothProjectiveVariety ℂ) :
    (modelData X).hodge_class_filtration 0 = ⊤ := by
  rw [HodgeData.hodge_class_filtration, modelData_filtration_zero_top,
    Submodule.restrictScalars_top, Submodule.comap_top]

theorem modelData_coherent (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (modelData X) := by
  refine ⟨?_, ?_⟩
  · intro n p q hdeg
    have hbot : modelSubspace n p q = (⊥ : Submodule ℂ ℂ) := by
      by_cases h : p = 0 ∧ q = n
      · rw [modelSubspace, if_pos h]
        omega
      · rw [modelSubspace, if_neg h]
    rw [modelData_subspace, hbot]
    rfl
  · intro p
    by_cases hp : p = 0
    · subst hp
      rw [modelData_hodge_class_zero X, modelData_class_filtration_zero X]
    · rw [modelData_hodge_class_bot X hp, modelData_class_filtration_bot X hp]

theorem modelData_algebraic_zero_top (X : SmoothProjectiveVariety ℂ) :
    (modelData X).algebraic_cohomology 0 = ⊤ := by
  rw [HodgeData.algebraic_cohomology]
  have hcc : Set.range ((modelData X).cycle_class 0) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨x, ?_⟩
    show (if (0 : ℕ) = 0 then x else 0) = x
    rw [if_pos rfl]
  rw [hcc, Submodule.span_univ]

theorem modelData_disjoint (X : SmoothProjectiveVariety ℂ) :
    ∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (modelData X).hodge_subspace n p q ⊓ (modelData X).hodge_subspace n p' q' = ⊥ := by
  intro n p q p' q' _hpq _hpq' hne
  show (if p = 0 ∧ q = n then (⊤ : Submodule ℂ ((modelData X).cohomology_c n)) else ⊥) ⊓
    (if p' = 0 ∧ q' = n then (⊤ : Submodule ℂ ((modelData X).cohomology_c n)) else ⊥) = ⊥
  by_cases hA : p = 0 ∧ q = n
  · by_cases hB : p' = 0 ∧ q' = n
    · exact absurd (Prod.ext (hA.1.trans hB.1.symm) (hA.2.trans hB.2.symm)) hne
    · rw [if_pos hA, if_neg hB, top_inf_eq]
  · rw [if_neg hA, bot_inf_eq]

/-- **The candidate anchors are jointly satisfiable.**  Coherence, degree-zero span, pairwise
disjointness and properness all hold at one data package, so requiring properness does not make the
repaired interface vacuous from this direction. -/
theorem proper_model_satisfies_anchors (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (modelData X) ∧
    (modelData X).algebraic_cohomology 0 = ⊤ ∧
    (∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (modelData X).hodge_subspace n p q ⊓ (modelData X).hodge_subspace n p' q' = ⊥) ∧
    (modelData X).hodge_class 1 ≠ ⊤ :=
  ⟨modelData_coherent X, modelData_algebraic_zero_top X, modelData_disjoint X,
    modelData_proper X⟩

/-! ### Completing the proper model as a realization-level package

`modelData` already has coherence, degree-zero span and pairwise-disjoint summands.  Two things are
still missing before it can stand for a realization: the decomposition must span every degree, and
it should be checked that the Hodge conjectures actually *holds* there -- otherwise the package would
be a counterexample rather than a witness of non-vacuity. -/

/-- The decomposition spans every degree: the `H^{0,n}` summand fills degree `n`. -/
theorem modelData_decomposition_spans (X : SmoothProjectiveVariety ℂ) :
    ∀ n : ℕ, (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = n),
      (modelData X).hodge_subspace n p q) = ⊤ := by
  intro n
  refine le_antisymm le_top ?_
  calc ⊤ = (modelData X).hodge_subspace n 0 n := by
        rw [modelData_subspace]; exact (modelSubspace_zero n).symm
    _ ≤ (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_h : p + q = n), (modelData X).hodge_subspace n p q) := by
        refine le_trans ?_ (le_iSup (fun p : ℕ => ⨆ q : ℕ, ⨆ (_h : p + q = n),
          (modelData X).hodge_subspace n p q) 0)
        refine le_trans ?_ (le_iSup (fun q : ℕ => ⨆ (_h : 0 + q = n),
          (modelData X).hodge_subspace n 0 q) n)
        exact le_iSup (fun (_h : 0 + n = n) => (modelData X).hodge_subspace n 0 n) (by omega)

/-- In every positive degree the algebraic cohomology is `⊥`: the cycle-class map is zero there. -/
theorem modelData_algebraic_bot_of_pos (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelData X).algebraic_cohomology p = ⊥ := by
  rw [HodgeData.algebraic_cohomology, Submodule.span_eq_bot]
  intro x hx
  obtain ⟨Z, rfl⟩ := hx
  show (if p = 0 then Z else (0 : ℚ)) = (0 : ℚ)
  rw [if_neg hp]

/-- The Hodge conjecture holds at the proper model -- but **vacuously** in every positive degree.  This
must be stated plainly: the containment is `⊥ ≤ ⊥` there, so the package is NOT a witness of the
conjecture's content, only of its admissibility.  `modelData_vacuous_in_positive_degree` records the
vacuous part explicitly. -/
theorem modelData_hodgeConjecture (X : SmoothProjectiveVariety ℂ) :
    _root_.MillenniumHodge.HodgeConjecture X (modelData X) := by
  intro p
  by_cases hp : p = 0
  · subst hp
    rw [modelData_hodge_class_zero X, modelData_algebraic_zero_top X]
  · rw [modelData_hodge_class_bot X hp, modelData_algebraic_bot_of_pos X hp]

/-- **The vacuity, stated.**  In every positive degree both sides of the containment are `⊥`, while
the ambient module is nontrivial.  So `modelData` satisfies the conjecture *vacuously* above degree
zero -- it is an admissible package, not a substantive witness. -/
theorem modelData_vacuous_in_positive_degree (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelData X).hodge_class p = ⊥ ∧ (modelData X).algebraic_cohomology p = ⊥ ∧
      Nontrivial ((modelData X).cohomology_q (2 * p)) := by
  refine ⟨modelData_hodge_class_bot X hp, modelData_algebraic_bot_of_pos X hp, ?_⟩
  rw [modelData_cohomology_q]
  infer_instance

/-! ### Inhabitance of the realization type itself

`HodgeTheoryRealization` requires a varietywise assignment that is coherent, has injective rational
complexification, and has spanning Hodge summands.  `modelData` supplies all three, so the realization
type is **non-empty**.  That is a different statement from `IsCanonical` being inhabited (which needs
the Betti and geometric-cycle anchors), and it rules out one vacuity route. -/

/-- The varietywise assignment built from `modelData`. -/
noncomputable def modelAssignment : HodgeTheoryAssignment.{0, 0, 0} where
  data := fun X => modelData X
  coherent := fun X => modelData_coherent X

/-- The realization built from it. -/
noncomputable def modelRealization : HodgeTheoryRealization.{0, 0, 0} where
  assignment := modelAssignment
  extension_injective := fun X n => modelData_extension_injective X n
  hodge_decomposition_spans := fun X n => modelData_decomposition_spans X n

/-- **The realization type is inhabited.**  So `ClayHodge` does not quantify over an empty type, and
the "no realizations at all" route to vacuity is closed. -/
theorem realization_type_inhabited : Nonempty HodgeTheoryRealization.{0, 0, 0} :=
  ⟨modelRealization⟩

/-! ### What the model realization does and does not witness

`ClayStatement` holds at `modelRealization`, but only because the containment is trivial above degree
zero.  Stating that plainly keeps the package from being read as a substantive witness. -/

/-- The model realization does satisfy the Clay statement. -/
theorem modelRealization_clayStatement : modelRealization.ClayStatement := by
  rw [Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le]
  intro X p
  have hX : modelRealization.assignment.data X = modelData X := rfl
  by_cases hp : p = 0
  · subst hp
    rw [hX, modelData_hodge_class_zero X, modelData_algebraic_zero_top X]
  · rw [hX, modelData_hodge_class_bot X hp, modelData_algebraic_bot_of_pos X hp]

/-- **But it witnesses nothing above degree zero.**  In every positive degree both sides are `⊥`, so
the containment is vacuous there.  `modelRealization` therefore shows only that the interface admits
a realization at all, not that the conjecture has content. -/
theorem modelRealization_vacuous_above_zero (X : SmoothProjectiveVariety ℂ) {p : ℕ} (hp : p ≠ 0) :
    (modelRealization.assignment.data X).hodge_class p = ⊥ ∧
      (modelRealization.assignment.data X).algebraic_cohomology p = ⊥ ∧
      Nontrivial ((modelRealization.assignment.data X).cohomology_q (2 * p)) :=
  modelData_vacuous_in_positive_degree X hp

end Tests.Hodge.ProperModel