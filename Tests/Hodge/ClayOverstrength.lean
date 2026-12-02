import Tests.Hodge.SummandSizeGap
import Tests.Hodge.ConstraintLedger

/-!
# ClayHodge, as currently anchored, demands far more than the Hodge conjecture

`SummandSizeGap.lean` showed that a single inflated summand is not excluded by the anchors.
This file draws the consequence: **from any canonical realization one can build another canonical
realization -- same cohomology, same Betti equivalences, same geometric cycles, same cycle classes --
whose `(p,p)` summand is the whole group**.  At that realization the Clay containment reads

`⊤ ≤ algebraic_cohomology p`,

i.e. *every* rational even-degree class must be spanned by cycle classes.  `ClayHodge` quantifies
over all canonical realizations, so it implies full cycle span in every degree for every variety.
A faithful Hodge theory has transcendental classes, so that conclusion is false: the interface,
as it stands, is stronger than the Hodge conjecture.

This does not refute `ClayHodge` unconditionally -- it starts from a canonical realization.  It is
a sharp conditional: the missing numerical anchor (`dim H^{p,p} = h^{p,p}`) is **necessary**, not
cosmetic.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.ClayOverstrength

universe u1 u2 u3

/-- One nonzero summand per degree: the diagonal `(p,p)` in even degree `2p`, and `(0,n)` in odd
degree `n`; every other summand is `⊥`.  Parametrised by the ambient complex module, so it applies
to `HodgeData` cohomology groups without changing their type. -/
noncomputable def inflateSubspace (M : Type*) [AddCommGroup M] [Module ℂ M] (n p q : ℕ) :
    Submodule ℂ M :=
  if (p = q ∧ n = 2 * p) ∨ (p = 0 ∧ q = n ∧ ¬ 2 ∣ n) then ⊤ else ⊥

/-- The condition under which the inflated summand is the whole group. -/
def inflateCond (n p q : ℕ) : Prop :=
  (p = q ∧ n = 2 * p) ∨ (p = 0 ∧ q = n ∧ ¬ 2 ∣ n)

theorem inflateSubspace_eq_top_of_cond (M : Type*) [AddCommGroup M] [Module ℂ M]
    {n p q : ℕ} (h : inflateCond n p q) : inflateSubspace M n p q = ⊤ := by
  unfold inflateSubspace inflateCond at *
  exact if_pos h

theorem inflateSubspace_eq_bot_of_not_cond (M : Type*) [AddCommGroup M] [Module ℂ M]
    {n p q : ℕ} (h : ¬ inflateCond n p q) : inflateSubspace M n p q = ⊥ := by
  unfold inflateSubspace inflateCond at *
  exact if_neg h

/-- The condition forces `p + q = n`, so an off-degree summand is off the diagonal. -/
theorem inflateSubspace_eq_bot_of_degree_ne (M : Type*) [AddCommGroup M] [Module ℂ M]
    {n p q : ℕ} (h : p + q ≠ n) : inflateSubspace M n p q = ⊥ := by
  refine inflateSubspace_eq_bot_of_not_cond M ?_
  intro c
  rcases c with ⟨_, hn⟩ | ⟨_, hqn, _⟩
  · omega
  · omega
theorem inflateSubspace_diagonal (M : Type*) [AddCommGroup M] [Module ℂ M] (p : ℕ) :
    inflateSubspace M (2 * p) p p = ⊤ := by
  exact inflateSubspace_eq_top_of_cond M (Or.inl ⟨rfl, rfl⟩)

theorem inflateCond_unique {n p q p' q' : ℕ} (hpq : p + q = n) (hpq' : p' + q' = n)
    (h : inflateCond n p q) (h' : inflateCond n p' q') : p = p' ∧ q = q' := by
  unfold inflateCond at h h'
  rcases h with ⟨hEq, hn⟩ | ⟨hp0, hqn, hodd⟩
  · rcases h' with ⟨hEq', hn'⟩ | ⟨hp0', hqn', hodd'⟩
    · omega
    · exfalso
      exact hodd' (⟨p, by omega⟩ : 2 ∣ n)
  · rcases h' with ⟨hEq', hn'⟩ | ⟨hp0', hqn', hodd'⟩
    · exfalso
      exact hodd (⟨p', by omega⟩ : 2 ∣ n)
    · omega

/-- Replace the Hodge decomposition by the inflated one; every other field, in particular
`cycle_class`, is untouched. -/
noncomputable def inflateData {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeData.{u1, u2, u3} X :=
  { d with
    hodge_subspace := fun n p q => inflateSubspace (d.cohomology_c n) n p q
    cycle_class_is_pp := by
      intro p Z
      rw [inflateSubspace_diagonal (d.cohomology_c (2 * p)) p]
      exact Submodule.mem_top }

theorem inflateData_hodge_subspace {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (n p q : ℕ) :
    (inflateData d).hodge_subspace n p q = inflateSubspace (d.cohomology_c n) n p q := rfl

theorem inflateData_hodge_class_eq_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) : (inflateData d).hodge_class p = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro x _
  rw [HodgeData.hodge_class]
  show (inflateData d).extension_of_scalars_qc (2 * p) x ∈
    Submodule.restrictScalars ℚ ((inflateData d).hodge_subspace (2 * p) p p)
  rw [inflateData_hodge_subspace, inflateSubspace_diagonal (d.cohomology_c (2 * p)) p]
  exact Submodule.mem_top

theorem inflateData_filtration_eq_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) : (inflateData d).hodge_filtration (2 * p) p = ⊤ := by
  have hpp : 2 * p - p = p := by omega
  have hs : (inflateData d).hodge_subspace (2 * p) p (2 * p - p) = ⊤ := by
    rw [hpp]
    exact (inflateData_hodge_subspace d (2 * p) p p).trans
      (inflateSubspace_diagonal (d.cohomology_c (2 * p)) p)
  refine le_antisymm le_top ?_
  calc ⊤ = (inflateData d).hodge_subspace (2 * p) p (2 * p - p) := hs.symm
    _ ≤ (inflateData d).hodge_filtration (2 * p) p :=
      HodgeData.hodge_subspace_le_hodge_filtration (inflateData d) (2 * p) p p le_rfl (by omega)

theorem inflateData_hodge_class_filtration_eq_top {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    (inflateData d).hodge_class_filtration p = ⊤ := by
  refine eq_top_iff.mpr ?_
  intro x _
  rw [HodgeData.hodge_class_filtration, inflateData_filtration_eq_top]
  exact Submodule.mem_top

theorem inflateData_coherent {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) :
    HodgeDataCoherence (inflateData d) := by
  refine ⟨?_, ?_⟩
  · intro n p q hdeg
    exact inflateSubspace_eq_bot_of_degree_ne _ hdeg
  · intro p
    rw [inflateData_hodge_class_eq_top, inflateData_hodge_class_filtration_eq_top]

theorem inflateData_summands_disjoint {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) :
    ∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (inflateData d).hodge_subspace n p q ⊓ (inflateData d).hodge_subspace n p' q' = ⊥ := by
  intro n p q p' q' hpq hpq' hne
  change inflateSubspace (d.cohomology_c n) n p q ⊓
    inflateSubspace (d.cohomology_c n) n p' q' = ⊥
  by_cases hA : inflateCond n p q
  · have htopA : inflateSubspace (d.cohomology_c n) n p q = ⊤ :=
      inflateSubspace_eq_top_of_cond _ hA
    by_cases hB : inflateCond n p' q'
    · have htopB : inflateSubspace (d.cohomology_c n) n p' q' = ⊤ :=
        inflateSubspace_eq_top_of_cond _ hB
      exact absurd (inflateCond_unique hpq hpq' hA hB)
        (fun h => hne (Prod.ext h.1 h.2))
    · rw [htopA, inflateSubspace_eq_bot_of_not_cond _ hB, inf_bot_eq]
  · rw [inflateSubspace_eq_bot_of_not_cond _ hA, bot_inf_eq]

theorem inflateData_decomposition_spans {X : SmoothProjectiveVariety ℂ}
    (d : HodgeData.{u1, u2, u3} X) :
    ∀ n : ℕ, (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_hpq : p + q = n),
      (inflateData d).hodge_subspace n p q) = ⊤ := by
  intro n
  obtain ⟨p, q, hpq, htop⟩ : ∃ p q : ℕ, p + q = n ∧
      (inflateData d).hodge_subspace n p q = ⊤ := by
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r, r, by omega, ?_⟩
      rw [inflateData_hodge_subspace]
      exact inflateSubspace_eq_top_of_cond _ (Or.inl ⟨rfl, by omega⟩)
    · refine ⟨0, n, by omega, ?_⟩
      rw [inflateData_hodge_subspace]
      exact inflateSubspace_eq_top_of_cond _ (Or.inr ⟨rfl, rfl, by omega⟩)
  refine le_antisymm le_top ?_
  calc ⊤ = (inflateData d).hodge_subspace n p q := htop.symm
    _ ≤ (⨆ p' : ℕ, ⨆ q' : ℕ, ⨆ (_h : p' + q' = n),
        (inflateData d).hodge_subspace n p' q') := by
      refine le_trans ?_ (le_iSup (fun p' : ℕ => ⨆ q' : ℕ, ⨆ (_h : p' + q' = n),
        (inflateData d).hodge_subspace n p' q') p)
      refine le_trans ?_ (le_iSup (fun q' : ℕ => ⨆ (_h : p + q' = n),
        (inflateData d).hodge_subspace n p q') q)
      exact le_iSup (fun (_h : p + q = n) => (inflateData d).hodge_subspace n p q) hpq

/-- Replace the Hodge decomposition throughout a realization: cohomology, cycle classes, geometric
cycle data and Betti equivalences are all inherited unchanged. -/
noncomputable def inflateRealization (R : HodgeTheoryRealization.{u1, u2, u3}) :
    HodgeTheoryRealization.{u1, u2, u3} where
  assignment :=
    { data := fun X => inflateData (R.assignment.data X)
      coherent := fun X => inflateData_coherent (R.assignment.data X) }
  extension_injective := fun X n => R.extension_injective X n
  hodge_decomposition_spans := fun X n => inflateData_decomposition_spans (R.assignment.data X) n

/-- **The inflated realization is still canonical.**  Every anchor is either inherited verbatim
(cohomology, geometric cycles, nonzero cycle classes, degree-zero span -- all of which read fields
that inflation does not touch) or explicitly re-proved (`hodge_summands_disjoint`). -/
theorem inflateRealization_isCanonical (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) : (inflateRealization R).IsCanonical where
  rational_cohomology_is_betti := hR.rational_cohomology_is_betti
  complex_cohomology_is_betti := hR.complex_cohomology_is_betti
  algebraic_cycles_are_geometric := hR.algebraic_cycles_are_geometric
  cycle_class_nontrivial := hR.cycle_class_nontrivial
  fundamental_class_nontrivial := hR.fundamental_class_nontrivial
  degree_zero_cycles_span := hR.degree_zero_cycles_span
  hodge_summands_disjoint := fun X => inflateData_summands_disjoint (R.assignment.data X)

/-- At the inflated realization the Clay containment, in every degree, is the demand that the whole
rational group be spanned by cycle classes. -/
theorem inflated_realization_clay_means_full_span (R : HodgeTheoryRealization.{u1, u2, u3})
    (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ((inflateRealization R).ClayStatement →
      (R.assignment.data X).algebraic_cohomology p = ⊤) := by
  intro hclay
  rw [Tests.Hodge.ConstraintLedger.clayStatement_iff_hodge_class_le] at hclay
  have hle : ((inflateRealization R).assignment.data X).hodge_class p ≤
      ((inflateRealization R).assignment.data X).algebraic_cohomology p := hclay X p
  have htop : ((inflateRealization R).assignment.data X).hodge_class p = ⊤ :=
    inflateData_hodge_class_eq_top (R.assignment.data X) p
  rw [htop, top_le_iff] at hle
  exact hle

/-- **The sharp conditional.**  If any canonical realization exists at all, then `ClayHodge`
implies that the cycle classes of that realization span *every* even-degree rational group.
That conclusion is strictly stronger than the Hodge conjecture. -/
theorem clayHodge_forces_full_span (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) : ClayHodge.{u1, u2, u3} →
      ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
        (R.assignment.data X).algebraic_cohomology p = ⊤ :=
  fun hclay X p =>
    inflated_realization_clay_means_full_span R X p
      (hclay (inflateRealization R) (inflateRealization_isCanonical R hR))

/-- **`ClayHodge` is refutable by an inflated realization.**  A single canonical realization whose
cycle classes fail to span one even-degree rational group already falsifies the universal statement,
because the inflated realization of that same realization is also canonical and *demands* full span
in every degree.  So `ClayHodge` does not merely imply the Hodge conjecture -- it implies a strictly
stronger, generally false, uniform statement. -/
theorem not_clayHodge_of_nonfull_span (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X : SmoothProjectiveVariety ℂ) (p : ℕ)
    (hne : (R.assignment.data X).algebraic_cohomology p ≠ ⊤) :
    ¬ ClayHodge.{u1, u2, u3} := by
  intro hclay
  exact hne (clayHodge_forces_full_span R hR hclay X p)

/-- The direction proved above, stated as an implication between the two *global* statements: a
non-full span in any canonical realization refutes `ClayHodge`, and conversely `ClayHodge` forces full
span in every canonical realization.  So on the anchored interface the Clay target is equivalent to
a uniform full-span demand that a faithful Hodge theory would fail. -/
theorem clayHodge_iff_full_span_all :
    ClayHodge.{u1, u2, u3} ↔
      ∀ (R : HodgeTheoryRealization.{u1, u2, u3}), R.IsCanonical →
        ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
          (R.assignment.data X).algebraic_cohomology p = ⊤ := by
  constructor
  · intro hclay R hR
    exact clayHodge_forces_full_span R hR hclay
  · intro hspan R hR X p x _hx
    exact (HodgeData.mem_algebraic_cohomology_iff_cycle_span (R.assignment.data X) p x).mp
      (by rw [hspan R hR X p]; exact Submodule.mem_top)

/-! ### A geometric refutation predicate

A rational class that no algebraic cycle combination can produce is exactly what a variety with
transcendental cohomology has (e.g. a K3 surface: `b₂ = 22` but `Pic = 20`).  Naming it makes the
refutation below read as geometry rather than as data substitution. -/

/-- `R` admits a rational class that is **not** algebraic: a transcendental rational class. -/
def TranscendentalRationalClass (R : HodgeTheoryRealization.{u1, u2, u3}) : Prop :=
  ∃ (X : SmoothProjectiveVariety ℂ) (p : ℕ) (x : (R.assignment.data X).cohomology_q (2 * p)),
    x ∉ (R.assignment.data X).algebraic_cohomology p

/-- **A faithful realization refutes `ClayHodge`.**  If a canonical realization has a
transcendental rational class -- as the Hodge theory of any variety with `b₂ > Pic` does -- then
`ClayHodge` is false, because the inflated realization of that same data is canonical and forces full
cycle span.  This is the sharpest form of the over-strength defect: not "too strong", but *false*. -/
theorem clayHodge_false_of_transcendental (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (ht : TranscendentalRationalClass R) : ¬ ClayHodge.{u1, u2, u3} := by
  rintro hclay
  obtain ⟨X, p, x, hx⟩ := ht
  refine hx ?_
  rw [clayHodge_forces_full_span R hR hclay X p]
  exact Submodule.mem_top

/-- Contrapositive: `ClayHodge` denies the existence of transcendental rational classes in every
canonical realization. -/
theorem clayHodge_forbids_transcendental :
    ClayHodge.{u1, u2, u3} →
      ∀ R : HodgeTheoryRealization.{u1, u2, u3}, R.IsCanonical →
        ¬ TranscendentalRationalClass R := by
  intro hclay R hR ht
  exact clayHodge_false_of_transcendental R hR ht hclay

/-- Consistency: a transcendental class can never sit in degree zero.  Degree-zero cycles span
`H⁰` for every canonical realization, so the refutation must come from `p ≥ 1` -- matching
`Tests/Hodge/ClayReducesToOne.lean`, which reduces the Clay statement to the positive degrees. -/
theorem transcendental_degree_pos (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X : SmoothProjectiveVariety ℂ)
    (x : (R.assignment.data X).cohomology_q 0)
    (hx : x ∉ (R.assignment.data X).algebraic_cohomology 0) : False := by
  rw [hR.degree_zero_cycles_span X] at hx
  exact hx Submodule.mem_top

end Tests.Hodge.ClayOverstrength