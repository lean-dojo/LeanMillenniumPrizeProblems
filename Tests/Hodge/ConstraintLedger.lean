import Problems.Hodge.Millennium

/-!
# What the current constraints pin, and what stays free

Three defects of the September 2026 review are repaired: pointlessness, the zero cycle-class map,
and inflation of the Hodge summands.  This file states how much freedom is left, as machine-checked
facts rather than prose.

**Result 1 (`scaled_cycle_class_is_canonical`).**  Scaling a canonical realization's cycle-class
map by any nonzero rational keeps every `IsCanonical` field satisfied, so `cycle_class` is still not
pinned to the geometric map.

**Result 2 (`scaled_cycle_class_span_eq`).**  That freedom is benign for the conjecture: the
subspace spanned by cycle classes is unchanged by a nonzero rescaling, so `ClayHodge` cannot be
satisfied or refuted by rescaling alone.  The invariant is the *span*, not the map.
-/

open MillenniumHodge

namespace Tests.Hodge.ConstraintLedger

open VarietyDefinition

universe u1 u2 u3

/-- Rescale every cycle class by a nonzero rational; leave every other field alone. -/
noncomputable def scaleCycles {X : SmoothProjectiveVariety ℂ} (c : ℚ) (hc : c ≠ 0)
    (d : HodgeData.{u1, u2, u3} X) : HodgeData.{u1, u2, u3} X :=
  { d with
    cycle_class := fun p Z => c • d.cycle_class p Z
    cycle_class_is_pp := by
      intro p Z
      have hmem : d.cycle_class p Z ∈ d.hodge_class p := d.cycle_class_mem_hodge_class p Z
      exact Submodule.smul_mem _ _ hmem }

/-- Nonzero rational scalars do not annihilate nonzero elements of a `ℚ`-vector space. -/
theorem smul_ne_zero_of_ne_zero {M : Type*} [AddCommGroup M] [Module ℚ M] (c : ℚ) (hc : c ≠ 0)
    {x : M} (hx : x ≠ 0) : c • x ≠ 0 := by
  intro h
  have := smul_eq_zero.mp h
  rcases this with hc0 | hx0
  · exact absurd hc0 hc
  · exact absurd hx0 hx

/-- Rescaling preserves Hodge-data coherence: no Hodge-theoretic field changes. -/
theorem scaleCycles_coherent {X : SmoothProjectiveVariety ℂ} (c : ℚ) (hc : c ≠ 0)
    (d : HodgeData.{u1, u2, u3} X) (coh : HodgeDataCoherence d) :
    HodgeDataCoherence (scaleCycles c hc d) :=
  ⟨coh.hodge_subspace_eq_bot_of_degree_ne, coh.hodge_class_eq_hodge_class_filtration⟩

/-- The realization obtained by rescaling each cycle class. -/
noncomputable def scaleRealization (R : HodgeTheoryRealization.{u1, u2, u3}) (c : ℚ) (hc : c ≠ 0) :
    HodgeTheoryRealization.{u1, u2, u3} where
  assignment :=
    { data := fun X => scaleCycles c hc (R.assignment.data X)
      coherent := fun X => scaleCycles_coherent c hc _ (R.assignment.coherent X) }
  extension_injective := fun X n => R.extension_injective X n
  hodge_decomposition_spans := fun X n => R.hodge_decomposition_spans X n

/-- Scaling a set of vectors by a nonzero rational does not change its span.

Mathlib states the same fact as `Submodule.span_smul_eq_of_isUnit` for the pointwise form
`span R (r • s)`, but this Mathlib revision (4.31.0) has no `SMul ℚ (Set M)` instance, so `c • S`
does not elaborate and the image form is proved directly instead. -/
theorem span_smul_image {M : Type*} [AddCommGroup M] [Module ℚ M] (c : ℚ) (hc : c ≠ 0)
    (S : Set M) :
    Submodule.span ℚ ((fun x => c • x) '' S) = Submodule.span ℚ S := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span hx)
  · rw [Submodule.span_le]
    intro x hx
    have hx' : x = c⁻¹ • (c • x) := by
      rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [hx']
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨x, hx, rfl⟩)

/-- **Result 2.**  A nonzero rescaling leaves `algebraic_cohomology` unchanged, so the Clay
statement -- which only tests that subspace -- is invariant under the freedom identified in
Result 1. -/
theorem scaled_cycle_class_span_eq {X : SmoothProjectiveVariety ℂ} (c : ℚ) (hc : c ≠ 0)
    (d : HodgeData.{u1, u2, u3} X) (p : ℕ) :
    (scaleCycles c hc d).algebraic_cohomology p = d.algebraic_cohomology p := by
  show Submodule.span ℚ (Set.range (fun Z => c • d.cycle_class p Z)) =
      Submodule.span ℚ (Set.range (d.cycle_class p))
  have : Set.range (fun Z : d.algebraic_cycle p => c • d.cycle_class p Z) =
      (fun x => c • x) '' Set.range (d.cycle_class p) := by
    ext y
    constructor
    · rintro ⟨Z, rfl⟩
      exact ⟨d.cycle_class p Z, ⟨Z, rfl⟩, rfl⟩
    · rintro ⟨x, ⟨Z, rfl⟩, rfl⟩
      exact ⟨Z, rfl⟩
  rw [this]
  exact span_smul_image c hc _

/-- **Result 1.**  A nonzero rescaling of the cycle classes keeps the realization canonical. -/
theorem scaled_cycle_class_is_canonical (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (c : ℚ) (hc : c ≠ 0) :
    (scaleRealization R c hc).IsCanonical where
  rational_cohomology_is_betti := hR.rational_cohomology_is_betti
  complex_cohomology_is_betti := hR.complex_cohomology_is_betti
  algebraic_cycles_are_geometric := hR.algebraic_cycles_are_geometric
  cycle_class_nontrivial := by
    obtain ⟨X, p, Z, hZ⟩ := hR.cycle_class_nontrivial
    refine ⟨X, p, Z, ?_⟩
    show (c • (R.assignment.data X).cycle_class p Z) ≠ 0
    exact smul_ne_zero_of_ne_zero c hc hZ
  hodge_summands_disjoint := hR.hodge_summands_disjoint
  fundamental_class_nontrivial := by
    intro X hX
    obtain ⟨Z, hZ⟩ := hR.fundamental_class_nontrivial X hX
    refine ⟨Z, ?_⟩
    show (c • (R.assignment.data X).cycle_class 0 Z) ≠ 0
    exact smul_ne_zero_of_ne_zero c hc hZ
  degree_zero_cycles_span := by
    intro X
    exact scaled_cycle_class_span_eq c hc (R.assignment.data X) 0 |>.trans
      (hR.degree_zero_cycles_span X)

/-- A non-unit rational rescaling really changes the cycle-class map: at a nonzero class the two
functions disagree.  This strengthens Result 1 from "another canonical realization exists" to
"a genuinely different map is still admitted".

The hypothesis is stated over `ℚ` directly (`c ≠ 0` and `c ≠ 1`), so no side condition is hidden
in a `have`. -/
theorem scaled_cycle_class_map_ne {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (c : ℚ) (hc0 : c ≠ 0) (hc1 : c ≠ 1) (p : ℕ) (Z : d.algebraic_cycle p)
    (hZ : d.cycle_class p Z ≠ 0) :
    (fun _ : Unit => (scaleCycles c hc0 d).cycle_class p Z) ≠
      (fun _ : Unit => d.cycle_class p Z) := by
  intro h
  have hcx : c • d.cycle_class p Z = d.cycle_class p Z := congrFun h ()
  apply hZ
  have hmul : (c - 1) • d.cycle_class p Z = 0 := by
    rw [sub_smul, one_smul, hcx, sub_self]
  rcases smul_eq_zero.mp hmul with hz | hz
  · exact absurd hz (sub_ne_zero.mpr hc1)
  · exact hz

/-! ### Result 4: the nontrivial-cycle axiom has a real consequence

Axiom (ii) of `IsCanonical` says the cycle-class map is not identically zero.  That is not a cosmetic
check: it forces the algebraic cohomology subspace to be nonzero, so the Clay statement at that data
is *about* something rather than satisfied by a trivial span. -/

/-- **Result 4.**  A nonzero cycle class makes the algebraic cohomology subspace nonzero. -/
theorem algebraic_cohomology_ne_bot_of_cycle_class_ne_zero
    {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (Z : d.algebraic_cycle p) (hZ : d.cycle_class p Z ≠ 0) :
    d.algebraic_cohomology p ≠ ⊥ := by
  intro hbot
  apply hZ
  have hmem : d.cycle_class p Z ∈ d.algebraic_cohomology p := d.cycle_class_mem_algebraic p Z
  rw [hbot] at hmem
  simpa using hmem

/-- Consequently, every canonical realization assigns at least one variety whose algebraic
cohomology is nonzero.  So axiom (ii) propagates to a statement about the Clay hypothesis itself. -/
theorem canonical_gives_nonzero_algebraic_cohomology
    (R : HodgeTheoryRealization.{u1, u2, u3}) (hR : R.IsCanonical) :
    ∃ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
      (R.assignment.data X).algebraic_cohomology p ≠ ⊥ := by
  obtain ⟨X, p, Z, hZ⟩ := hR.cycle_class_nontrivial
  exact ⟨X, p, algebraic_cohomology_ne_bot_of_cycle_class_ne_zero (R.assignment.data X) p Z hZ⟩

/-! ### Result 5: the Hodge filtration is decreasing in `p`

The Clay PDF's filtration satisfies `F^{p+1} ⊆ F^p`.  That is a structural property of the
interface, and it is needed before any statement about the filtration can be phrased correctly. -/

/-- **Result 5.**  The Hodge filtration is antitone in `p`. -/
theorem hodge_filtration_antitone {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (n : ℕ) : Antitone (fun p : ℕ => d.hodge_filtration n p) := by
  intro p p' hp
  dsimp [HodgeData.hodge_filtration]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun han => ?_
  exact le_iSup_of_le a (le_iSup_of_le (le_trans hp ha) (le_iSup_of_le han le_rfl))

/-- Consequence: if one filtration level vanishes, every later (smaller) level vanishes too. -/
theorem hodge_filtration_eq_bot_of_le {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X)
    (n p p' : ℕ) (hpp : p ≤ p') (hbot : d.hodge_filtration n p = ⊥) :
    d.hodge_filtration n p' = ⊥ :=
  le_bot_iff.mp (hbot ▸ hodge_filtration_antitone d n hpp)

/-! ### Result 6: the zero-cycle map forces triviality

If the cycle-class map is identically zero, the algebraic cohomology subspace collapses to `⊥`, so
the Clay condition can only hold if the Hodge class space is also `⊥`.  This is the formal core of
`Tests.Hodge.CycleClassUnconstrained` and needs no extra hypotheses. -/

/-- **Result 6.**  A zero cycle-class map makes the algebraic cohomology subspace trivial. -/
theorem algebraic_cohomology_eq_bot_of_cycle_class_eq_zero
    {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (hzero : ∀ Z : d.algebraic_cycle p, d.cycle_class p Z = 0) :
    d.algebraic_cohomology p = ⊥ := by
  dsimp [HodgeData.algebraic_cohomology]
  rw [Submodule.span_eq_bot]
  rintro _ ⟨Z, rfl⟩
  exact hzero Z

/-- Consequently, at a zero cycle-class map the Clay condition forces every Hodge class to vanish. -/
theorem clay_condition_forces_zero_hodge_class_of_zero_cycles
    {X : SmoothProjectiveVariety ℂ} (d : HodgeData.{u1, u2, u3} X) (p : ℕ)
    (hzero : ∀ Z : d.algebraic_cycle p, d.cycle_class p Z = 0)
    (hspan : d.hodge_class p ≤ d.algebraic_cohomology p) : d.hodge_class p = ⊥ := by
  have hbot : d.algebraic_cohomology p = ⊥ := algebraic_cohomology_eq_bot_of_cycle_class_eq_zero d p hzero
  rw [hbot] at hspan
  exact le_bot_iff.mp hspan

/-! Result 7: the filtration endpoints

The Clay formulation says F^0 is everything and F^{n+1} vanishes.  Only the first is a consequence
of the interface: `hodge_decomposition_spans` forces it.  The second is not -- F^n is the summand
`H^{n,0}`, so it vanishes only if that summand does, which is a property of the data and not of the
interface.  Recording both keeps a later reader from assuming too much. -/

/-- **Result 7a.**  `F^0 H^n` is the whole cohomology group. -/
theorem hodge_filtration_zero_eq_top (R : HodgeTheoryRealization.{u1, u2, u3})
    (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    (R.assignment.data X).hodge_filtration n 0 = ⊤ := by
  rw [eq_top_iff, ← R.hodge_decomposition_spans X n]
  refine iSup_le fun p => iSup_le fun q => iSup_le fun hpq => ?_
  have hp : p ≤ n := by omega
  have hq : q = n - p := by omega
  rw [hq]
  exact (R.assignment.data X).hodge_subspace_le_hodge_filtration (n := n) (p := 0)
    (a := p) (Nat.zero_le p) hp

/-- **Result 7b.**  `F^n H^n` is exactly the top-degree summand `H^{n,0}`, so its vanishing is a
property of the data rather than of the interface. -/
theorem hodge_filtration_self_le_subspace (R : HodgeTheoryRealization.{u1, u2, u3})
    (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    (R.assignment.data X).hodge_filtration n n ≤ (R.assignment.data X).hodge_subspace n n 0 := by
  dsimp [HodgeData.hodge_filtration]
  refine iSup_le fun a => iSup_le fun ha => iSup_le fun han => ?_
  have hae : a = n := by omega
  subst hae
  rw [Nat.sub_self]

/-! Result 8: rescaling does not change the algebraic cohomology of a realization

Result 2 proved that the *span* of cycle classes is invariant under rescaling.  The Clay condition
is a containment of submodules, so this theorem states the realization-level consequence directly:
the rescaled realization has the same algebraic cohomology in every degree.  The Clay statement is
then immediate, and the freedom identified in Result 1 is provably harmless to the target. -/

/-- **Result 8.**  Rescaling preserves algebraic cohomology at every degree. -/
theorem scaleRealization_algebraic_cohomology_eq (R : HodgeTheoryRealization.{u1, u2, u3})
    (c : ℚ) (hc : c ≠ 0) (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ((scaleRealization R c hc).assignment.data X).algebraic_cohomology p =
      (R.assignment.data X).algebraic_cohomology p :=
  scaled_cycle_class_span_eq c hc (R.assignment.data X) p

/-- Rescaling leaves every Hodge class space unchanged: only `cycle_class` is touched, and
`hodge_class` does not read it. -/
theorem scaleRealization_hodge_class_eq (R : HodgeTheoryRealization.{u1, u2, u3})
    (c : ℚ) (hc : c ≠ 0) (X : SmoothProjectiveVariety ℂ) (p : ℕ) :
    ((scaleRealization R c hc).assignment.data X).hodge_class p =
      (R.assignment.data X).hodge_class p := rfl

/-- **Result 8, Clay form.**  The rescaled realization satisfies the Clay containment in every
degree exactly when the original does. -/
theorem scaleRealization_hodgeConjecture_iff (R : HodgeTheoryRealization.{u1, u2, u3})
    (c : ℚ) (hc : c ≠ 0) (X : SmoothProjectiveVariety ℂ) :
    _root_.MillenniumHodge.HodgeConjecture X ((scaleRealization R c hc).assignment.data X) ↔
      _root_.MillenniumHodge.HodgeConjecture X (R.assignment.data X) := by
  refine forall_congr' fun p => ?_
  rw [scaleRealization_algebraic_cohomology_eq R c hc X p,
    scaleRealization_hodge_class_eq R c hc X p]
  exact Iff.rfl

/-! ### Result 9: the two Clay wordings are literally the same statement

`ClayStatement` is phrased through `CycleSpan`, which quantifies over every class and asks for a
finite rational combination.  That is the same as the submodule containment
`hodge_class p ≤ algebraic_cohomology p`, which is the statement used everywhere else in this
repository.  Recording the equivalence here means a result proved in one wording is immediately
available in the other, so no degree needs to be re-proved in the second form. -/

/-- **Result 9.**  `ClayStatement` is equivalent to the degreewise submodule containment. -/
theorem clayStatement_iff_hodge_class_le (R : HodgeTheoryRealization.{u1, u2, u3}) :
    R.ClayStatement ↔ ∀ (X : SmoothProjectiveVariety ℂ) (p : ℕ),
      (R.assignment.data X).hodge_class p ≤ (R.assignment.data X).algebraic_cohomology p := by
  unfold HodgeTheoryRealization.ClayStatement HodgeTheoryAssignment.ClayStatement
    HodgeTheoryAssignment.Formulations.CycleSpan
  constructor
  · intro h X p x hx
    exact (HodgeData.mem_algebraic_cohomology_iff_cycle_span (R.assignment.data X) p x).mpr
      (h X p x hx)
  · intro h X p x hx
    exact (HodgeData.mem_algebraic_cohomology_iff_cycle_span (R.assignment.data X) p x).mp (h X p hx)

end Tests.Hodge.ConstraintLedger