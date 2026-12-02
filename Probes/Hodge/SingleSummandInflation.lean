import Problems.Hodge.Millennium

/-!
# One Hodge summand may still be inflated to the whole group

`MaximalHodgeBlocked.lean` showed that inflating *every* in-degree summand violates pairwise
disjointness.  That anchor bounds how *many* summands of a degree may be `⊤`; it says nothing about
how *large* a single summand may be.  This file records the gap that remains.

The model below has exactly one nonzero summand per degree, so `hodge_summands_disjoint` and
`hodge_decomposition_spans` both hold, and yet `hodge_class p = ⊤` for every `p`.  Under such a
decomposition the Clay containment requires `algebraic_cohomology p = ⊤` in every even degree:
*all* rational even-degree cohomology would have to be spanned by cycle classes -- strictly stronger
than the Hodge conjecture, and false for a variety with a transcendental class.

What is missing is a numerical constraint on the summands (`dim H^{p,p} = h^{p,p}` from a real Hodge
decomposition, or finite-dimensionality of `H^n`).  Framing matters: this does *not* refute
`ClayHodge`, because the model's cycle-class map is identically zero and so it is not a canonical
realization.  It shows that the anchor set alone does not pin the *size* of a Hodge summand.
-/

open MillenniumHodge VarietyDefinition

namespace Probes.Hodge.SingleSummandInflation

universe u1 u2 u3

/-- Exactly one summand per degree is nonzero: `H^{p,p}` in even degree `2p`, and `H^{0,n}` in odd
degree `n`.  Every other summand is `⊥`. -/
noncomputable def inflatedSubspace (n p q : ℕ) : Submodule ℂ ℂ :=
  if (p = q ∧ n = 2 * p) ∨ (p = 0 ∧ q = n ∧ ¬ 2 ∣ n) then ⊤ else ⊥

/-- Every summand is literally `⊤` or `⊥`. -/
theorem inflatedSubspace_eq_bot_or_top (n p q : ℕ) :
    inflatedSubspace n p q = ⊥ ∨ inflatedSubspace n p q = ⊤ := by
  classical
  unfold Probes.Hodge.SingleSummandInflation.inflatedSubspace
  split_ifs with h
  · exact Or.inr rfl
  · exact Or.inl rfl

/-- The diagonal case forces an even degree. -/
theorem diagonal_degree_even {n p : ℕ} (h : n = 2 * p) : 2 ∣ n :=
  ⟨p, by omega⟩

/-- A degree has at most one nonzero summand: the two nonzero cases are mutually exclusive. -/
theorem inflatedSubspace_unique {n p q p' q' : ℕ}
    (hpq : p + q = n) (hpq' : p' + q' = n)
    (h : inflatedSubspace n p q = ⊤) (h' : inflatedSubspace n p' q' = ⊤) :
    p = p' ∧ q = q' := by
  classical
  unfold Probes.Hodge.SingleSummandInflation.inflatedSubspace at h h'
  split_ifs at h h' with c c'
  · rcases c with ⟨heq, hn⟩ | ⟨hp0, hqn, hodd⟩
    · rcases c' with ⟨heq', hn'⟩ | ⟨hp0', hqn', hodd'⟩
      · omega
      · exfalso
        exact hodd' (diagonal_degree_even (by omega : n = 2 * p))
    · rcases c' with ⟨heq', hn'⟩ | ⟨hp0', hqn', hodd'⟩
      · exfalso
        exact hodd (diagonal_degree_even (by omega : n = 2 * p'))
      · omega
  · exact absurd h' (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)

/-- The inflated model: one-dimensional rational and complex cohomology in every degree, with the
single-summand decomposition above.  Its cycle-class map is identically zero, so it tests the
decomposition constraints only -- it is not a canonical realization. -/
noncomputable def inflatedData (X : SmoothProjectiveVariety ℂ) : HodgeData.{0, 0, 0} X where
  cohomology_q := fun _ => ℚ
  cohomology_q_add := fun _ => inferInstance
  cohomology_q_module := fun _ => inferInstance
  cohomology_c := fun _ => ℂ
  cohomology_c_add := fun _ => inferInstance
  cohomology_c_module_c := fun _ => inferInstance
  cohomology_c_module_q := fun _ => inferInstance
  cohomology_c_is_scalar_tower := fun _ => inferInstance
  extension_of_scalars_qc := fun _ => Algebra.linearMap ℚ ℂ
  hodge_subspace := fun n p q => inflatedSubspace n p q
  algebraic_cycle := fun _ => PUnit
  closed_analytic_subspace := fun _ => PUnit
  algebraic_cycle_codimension := fun p _ => p
  algebraic_cycle_codimension_eq := fun _ _ => rfl
  closed_analytic_subspace_codimension := fun p _ => p
  closed_analytic_subspace_codimension_eq := fun _ _ => rfl
  chow_equiv := fun _ => Equiv.refl PUnit
  cycle_class := fun _ _ => 0
  cycle_class_is_pp := fun _ _ => by simp

/-- **Disjointness holds.**  Since only one summand of a degree is nonzero, any two distinct ones
meet in `⊥`. -/
theorem inflatedData_summands_disjoint (X : SmoothProjectiveVariety ℂ) :
    ∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (inflatedData X).hodge_subspace n p q ⊓
        (inflatedData X).hodge_subspace n p' q' = ⊥ := by
  intro n p q p' q' hpq hpq' hne
  change inflatedSubspace n p q ⊓ inflatedSubspace n p' q' = ⊥
  rcases inflatedSubspace_eq_bot_or_top n p q with hA | hA
  · rw [hA, bot_inf_eq]
  rcases inflatedSubspace_eq_bot_or_top n p' q' with hB | hB
  · rw [hA, hB, inf_bot_eq]
  · exact absurd (inflatedSubspace_unique hpq hpq' hA hB) (fun h => hne (Prod.ext h.1 h.2))

/-- **The summands span.**  In every degree exactly one summand is `⊤`, so the supremum is `⊤`. -/
theorem inflatedData_decomposition_spans (X : SmoothProjectiveVariety ℂ) :
    ∀ n : ℕ, (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_hpq : p + q = n),
      (inflatedData X).hodge_subspace n p q) = ⊤ := by
  intro n
  obtain ⟨p, q, hpq, htop⟩ : ∃ p q : ℕ, p + q = n ∧
      (inflatedData X).hodge_subspace n p q = ⊤ := by
    rcases Nat.even_or_odd n with ⟨r, hr⟩ | ⟨r, hr⟩
    · refine ⟨r, r, by omega, ?_⟩
      change inflatedSubspace n r r = ⊤
      exact if_pos (Or.inl ⟨rfl, by omega⟩)
    · refine ⟨0, n, by omega, ?_⟩
      change inflatedSubspace n 0 n = ⊤
      exact if_pos (Or.inr ⟨rfl, rfl, by omega⟩)
  refine le_antisymm le_top ?_
  calc ⊤ = (inflatedData X).hodge_subspace n p q := htop.symm
    _ ≤ (⨆ p' : ℕ, ⨆ q' : ℕ, ⨆ (_hpq : p' + q' = n),
        (inflatedData X).hodge_subspace n p' q') := by
      refine le_trans ?_ (le_iSup (fun p' : ℕ => ⨆ q' : ℕ, ⨆ (_ : p' + q' = n),
        (inflatedData X).hodge_subspace n p' q') p)
      refine le_trans ?_ (le_iSup (fun q' : ℕ => ⨆ (_ : p + q' = n),
        (inflatedData X).hodge_subspace n p q') q)
      exact le_iSup (fun (_hpq : p + q = n) => (inflatedData X).hodge_subspace n p q) hpq

/-- **The diagonal summand is the whole group**, so every rational class is a Hodge class. -/
theorem inflatedData_hodge_class_eq_top (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (inflatedData X).hodge_class p = ⊤ := by
  have h : (inflatedData X).hodge_subspace (2 * p) p p = ⊤ := by
    change inflatedSubspace (2 * p) p p = ⊤
    exact if_pos (Or.inl ⟨rfl, rfl⟩)
  simp only [HodgeData.hodge_class, h]
  rw [Submodule.restrictScalars_top]
  exact Submodule.comap_top _

/-- Consequently every Hodge filtration also fills the whole group in degree `2p`. -/
theorem inflatedData_filtration_eq_top (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    (inflatedData X).hodge_filtration (2 * p) p = ⊤ := by
  have hpp : 2 * p - p = p := by omega
  have hs : (inflatedData X).hodge_subspace (2 * p) p (2 * p - p) = ⊤ := by
    rw [hpp]
    change inflatedSubspace (2 * p) p p = ⊤
    exact if_pos (Or.inl ⟨rfl, rfl⟩)
  refine le_antisymm le_top ?_
  calc ⊤ = (inflatedData X).hodge_subspace (2 * p) p (2 * p - p) := hs.symm
    _ ≤ (inflatedData X).hodge_filtration (2 * p) p := by
      refine le_trans ?_ (le_iSup (fun a : ℕ => ⨆ (_ : p ≤ a), ⨆ (_ : a ≤ 2 * p),
        (inflatedData X).hodge_subspace (2 * p) a (2 * p - a)) p)
      refine le_trans ?_ (le_iSup (fun (_hp : p ≤ p) => ⨆ (_ : p ≤ 2 * p),
        (inflatedData X).hodge_subspace (2 * p) p (2 * p - p)) le_rfl)
      exact le_iSup (fun (_h : p ≤ 2 * p) =>
        (inflatedData X).hodge_subspace (2 * p) p (2 * p - p)) (by omega)

/-- The inflated model is coherent: off-degree summands are `⊥` by construction, and the `(p,p)`
class of every degree fills the whole group on both sides. -/
theorem inflatedData_coherent (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (inflatedData X) := by
  refine ⟨?_, ?_⟩
  · intro n p q hdeg
    classical
    by_contra hne
    have htop := (inflatedSubspace_eq_bot_or_top n p q).resolve_left hne
    change inflatedSubspace n p q = ⊤ at htop
    unfold Probes.Hodge.SingleSummandInflation.inflatedSubspace at htop
    split_ifs at htop with c
    · rcases c with ⟨_, hn⟩ | ⟨_, hqn, _⟩
      · omega
      · omega
    · exact absurd htop (by simp)
  · intro p
    have hs : (inflatedData X).hodge_subspace (2 * p) p p = ⊤ := by
      change inflatedSubspace (2 * p) p p = ⊤
      exact if_pos (Or.inl ⟨rfl, rfl⟩)
    rw [HodgeData.hodge_class, HodgeData.hodge_class_filtration, hs,
      inflatedData_filtration_eq_top]

/-- **The residual gap, stated positively.**  This model satisfies `HodgeDataCoherence`, fills its
decomposition (`hodge_decomposition_spans`) and has pairwise-disjoint summands, yet in every degree
it has a Hodge class subspace that is the whole group.  So those three anchors together do not bound
the size of an individual Hodge summand; only a numerical constraint on `H^{p,p}` would.

The conclusion says exactly that, and does not overclaim: the model is not canonical, so this
does not refute `ClayHodge`. -/
theorem inflation_evades_anchor_set (X : SmoothProjectiveVariety ℂ) :
    HodgeDataCoherence (inflatedData X) ∧
    (∀ n : ℕ, (⨆ p : ℕ, ⨆ q : ℕ, ⨆ (_hpq : p + q = n),
      (inflatedData X).hodge_subspace n p q) = ⊤) ∧
    (∀ (n p q p' q' : ℕ), p + q = n → p' + q' = n → (p, q) ≠ (p', q') →
      (inflatedData X).hodge_subspace n p q ⊓
        (inflatedData X).hodge_subspace n p' q' = ⊥) ∧
    (∀ p : ℕ, (inflatedData X).hodge_class p = ⊤) := by
  exact ⟨inflatedData_coherent X, inflatedData_decomposition_spans X,
    inflatedData_summands_disjoint X, inflatedData_hodge_class_eq_top X⟩

/-- At this model the Clay containment would demand that even-degree cohomology be entirely spanned
by cycle classes.  Since the model's cycle-class map is zero, `algebraic_cohomology p = ⊥` while
`hodge_class p = ⊤`, so the containment fails -- the model is a coherent but non-canonical witness to
the interface gap. -/
theorem inflation_makes_clay_unprovable_at_data (X : SmoothProjectiveVariety ℂ)
    (p : ℕ) : ¬ ((inflatedData X).hodge_class p ≤ (inflatedData X).algebraic_cohomology p) :=
  by
  intro h
  rw [inflatedData_hodge_class_eq_top] at h
  have halg : (inflatedData X).algebraic_cohomology p = ⊥ := by
    rw [HodgeData.algebraic_cohomology, Submodule.span_eq_bot]
    intro x hx
    obtain ⟨Z, rfl⟩ := hx
    rfl
  rw [halg] at h
  have hbot : (⊤ : Submodule ℚ ℚ) = ⊥ := le_antisymm h bot_le
  have hne : (⊤ : Submodule ℚ ℚ) ≠ ⊥ := by
    intro heq
    have hmem : (1 : ℚ) ∈ (⊥ : Submodule ℚ ℚ) := by
      rw [← heq]
      exact Submodule.mem_top
    exact absurd hmem (by simp)
  exact hne hbot

end Probes.Hodge.SingleSummandInflation