module

public import Vendored.Hodge.Statement

/-!
# Non-vacuity and structural sanity checks

Ported from the Apache-2.0 licensed repository `hodge-computer/statement` (commit f65f5af,
2026-12-02).  Re-based onto Mathlib v4.31.0.

These are the checks that make the formal statement meaningful rather than empty: they establish
structural properties of the Hodge filtration, show the coniveau predicates behave as intended, and
exhibit concrete smooth projective varieties (all of `ℂℙ^N`, the point `ℂℙ^0`, and every Fermat
hypersurface including the sextic fourfold).

Edits against upstream: import paths only.
-/

@[expose] public section

/- v4.31 patches, carried over from the other modules of this port.

(a) In v4.31.0 `TopCat.Sheaf` is a `nonrec def` (semireducible) while v4.36.0 makes it a
`nonrec abbrev` (reducible); the upstream proofs rely on `AbSheaf X` unfolding to the underlying
sheaf category by `rfl`.

(b) v4.36.0 marks several definitions as `@[implicit_reducible]`; v4.31.0 does not, so `rfl` and
`simp` cannot see through them at `instances` transparency.  Both options are needed together -- the
same pair that took `HolomorphicDeRham` from 14 errors to 7. -/
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false
set_option allowUnsafeReducibility true in
attribute [local reducible] TopCat.Sheaf

/-!
# Non-Vacuity & Structural Sanity Checks for `HodgeStatement`

This module verifies basic structural properties and concrete inhabitants of the definitions in
`HodgeStatement`, ensuring that the formal statement of `GeneralizedHodgeConjecture` is
non-vacuous and behaves as expected on basic cases:

* `hodgeFiltration_antitone`: `F^q ≤ F^p` whenever `p ≤ q`.
* `hodgeFiltration_zero`: `F^0 H^k(X^an, ℂ) = ⊤`.
* `hodgeFiltration_eq_ker_of_gt` / `hodgeFiltration_eq_bot_of_gt_of_quasiIso`:
  for `p > d`, `F^p = ker(ι_*)` unconditionally, and `F^p = ⊥` whenever `constToHolDeRham X`
  is a quasi-isomorphism (the holomorphic Poincaré lemma).
* `hasHodgeConiveau_implies`: `HasHodgeConiveau X k c H` implies `IsHodgeSubstructure X k H`,
  `H_ℂ ≤ F^c`, and `H_ℂ ≤ \overline{F^c}`.
* `hasHodgeConiveau_zero_iff`: `HasHodgeConiveau X k 0 H ↔ IsHodgeSubstructure X k H`.
* `hasGeometricConiveau_bot`: the zero subspace `⊥` has geometric coniveau `≥ c` for all `k, c`.
* Concrete smooth projective varieties: `ℂℙ^N`, the point `ℂℙ^0` (with `zariskiDim = 0`),
  and every Fermat hypersurface `∑ z_i^m = 0` (`m ≥ 1`) in `ℂℙ^N` (`N ≥ 1`), including the
  Fermat sextic fourfold (`N = 5`, `m = 6`).
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### Structural Properties of the Hodge Filtration -/

/-- The Hodge filtration is decreasing: `p ≤ q → F^q H^k(X^an, ℂ) ≤ F^p H^k(X^an, ℂ)`. -/
theorem hodgeFiltration_antitone {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p q : ℕ} (h : p ≤ q) :
    hodgeFiltration X k q ≤ hodgeFiltration X k p :=
  filtrationSubmodule_antitone (holDeRhamComparison X) k (Int.ofNat_le.mpr h)

/-- The `0`-th step of the Hodge filtration is the entire cohomology space: `F^0 = ⊤`. -/
theorem hodgeFiltration_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ) :
    hodgeFiltration X k 0 = ⊤ :=
  filtrationSubmodule_eq_top_of_isZero_lt (holDeRhamComparison X) k (holDeRhamComplex_isZero_of_lt X)

/-- Unconditionally (without formalizing the holomorphic Poincaré lemma), `F^p` for `p > d`
equals the kernel of the comparison map `ι_* : H^k(X^an, ℂ) → ℍ^k(X^an, Ω^{•,hol})`. -/
theorem hodgeFiltration_eq_ker_of_gt {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    {p : ℕ} (hp : d < p) :
    letI : Module ℂ (Hypercohomology X.topCat (holDeRhamComparison X).complex k) :=
      hypercohomologyModule ⊤ (holDeRhamComparison X).smul k
    hodgeFiltration X k p = LinearMap.ker ((holDeRhamComparison X).comparisonLinearMap k) := by
  refine filtrationSubmodule_eq_ker_of_isZero_ge (holDeRhamComparison X) k p fun n hn => ?_
  exact holDeRhamComplex_isZero_of_gt X n (by omega)

/-- Under the holomorphic Poincaré lemma (`QuasiIso (constToHolDeRham X)`), `F^p = ⊥` for all
`p > d`. -/
theorem hodgeFiltration_eq_bot_of_gt_of_quasiIso {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (k : ℕ) {p : ℕ} (hp : d < p) [hqi : QuasiIso (constToHolDeRham X)] :
    hodgeFiltration X k p = ⊥ := by
  have : QuasiIso (holDeRhamComparison X).toComplex := hqi
  refine filtrationSubmodule_eq_bot_of_isZero_ge_of_quasiIso (holDeRhamComparison X) k p
    fun n hn => ?_
  exact holDeRhamComplex_isZero_of_gt X n (by omega)

/-! ### Properties of Hodge and Geometric Coniveau -/

/-- `HasHodgeConiveau X k c H` implies that `H` is a sub-Hodge structure and that `H_ℂ` lies
in both `F^c` and `\overline{F^c}`. -/
theorem hasHodgeConiveau_implies {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) (hH : HasHodgeConiveau X k c H) :
    IsHodgeSubstructure X k H ∧
      complexify H ≤ hodgeFiltration X k c ∧
      complexify H ≤ conjSubmodule (hodgeFiltration X k c) := by
  refine ⟨?_, ?_, ?_⟩
  · apply le_antisymm
    · refine le_trans hH.le ?_
      exact iSup₂_le fun p _ => le_iSup (fun q : Fin (k + 1) =>
        complexify H ⊓ hodgeComponent X k q.1 (k - q.1)) p
    · exact iSup_le fun _ => inf_le_left
  · rw [hH]
    refine iSup₂_le fun p hp => ?_
    exact le_trans inf_le_right (le_trans inf_le_left (hodgeFiltration_antitone X k hp.1))
  · rw [hH]
    refine iSup₂_le fun p hp => ?_
    refine le_trans inf_le_right (le_trans inf_le_right ?_)
    exact Submodule.map_mono (hodgeFiltration_antitone X k hp.2)

/-- Hodge coniveau `≥ 0` is equivalent to being a rational sub-Hodge structure. -/
theorem hasHodgeConiveau_zero_iff {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) :
    HasHodgeConiveau X k 0 H ↔ IsHodgeSubstructure X k H := by
  simp [HasHodgeConiveau, IsHodgeSubstructure]

/-- The zero subspace `⊥` trivially has geometric coniveau `≥ c` for all `k, c` (via `Z = ∅`). -/
theorem hasGeometricConiveau_bot {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ) :
    HasGeometricConiveau X k c ⊥ := by
  have hEmpty : IsClosed[zariskiTopology N] (∅ : Set (CP N)) := by
    let _ := zariskiTopology N
    exact isClosed_empty
  refine ⟨∅, hEmpty, Set.empty_subset _, ?_, bot_le⟩
  have hdim : zariskiDim (∅ : Set (CP N)) = ⊥ := by
    unfold zariskiDim topologicalKrullDim
    let _ : TopologicalSpace (∅ : Set (CP N)) :=
      TopologicalSpace.induced Subtype.val (zariskiTopology N)
    have : IsEmpty (IrreducibleCloseds (∅ : Set (CP N))) :=
      ⟨fun s => s.isIrreducible.nonempty.elim fun x _ => x.2⟩
    exact Order.krullDim_eq_bot_iff.mpr this
  rw [hdim]
  exact bot_le

/-! ### Concrete Smooth Projective Varieties -/

/-- The single point `ℂℙ^0` as a smooth `0`-dimensional projective variety. -/
def pointVariety : SmoothProjectiveVariety 0 0 :=
  SmoothProjectiveVariety.projectiveSpace 0

/-- The Zariski dimension of `ℂℙ^0` is `0`. -/
theorem zariskiDim_cp0 : zariskiDim (Set.univ : Set (CP 0)) = 0 := by
  unfold zariskiDim
  let t : TopologicalSpace (Set.univ : Set (CP 0)) :=
    TopologicalSpace.induced Subtype.val (zariskiTopology 0)
  have hsub : Subsingleton (CP 0) := by
    constructor
    intro x y
    induction x using Projectivization.ind with
    | h u hu =>
      induction y using Projectivization.ind with
      | h v hv =>
        have hu0 : u 0 ≠ 0 := by
          intro h
          apply hu
          ext i
          fin_cases i
          exact h
        have hv0 : v 0 ≠ 0 := by
          intro h
          apply hv
          ext i
          fin_cases i
          exact h
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (u 0 / v 0) (div_ne_zero hu0 hv0), ?_⟩
        ext i
        fin_cases i
        change (u 0 / v 0) * v 0 = u 0
        exact div_mul_cancel₀ (u 0) hv0
  have hsubU : Subsingleton (Set.univ : Set (CP 0)) := inferInstance
  have hneU : Nonempty (Set.univ : Set (CP 0)) :=
    ⟨⟨Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)), Set.mem_univ _⟩⟩
  have hdisc : @DiscreteTopology (Set.univ : Set (CP 0)) t :=
    @Subsingleton.discreteTopology _ t hsubU
  have hle : @topologicalKrullDim (Set.univ : Set (CP 0)) t ≤ 0 :=
    @topologicalKrullDim_zero_of_discreteTopology _ t hdisc
  have hge : 0 ≤ @topologicalKrullDim (Set.univ : Set (CP 0)) t := by
    unfold topologicalKrullDim Order.krullDim
    let ic : @IrreducibleCloseds (Set.univ : Set (CP 0)) t :=
      ⟨Set.univ,
        ⟨Set.univ_nonempty, fun u v _ _ h1 h2 => by
          obtain ⟨x, _, hxu⟩ := h1
          obtain ⟨y, _, hyv⟩ := h2
          rw [hsubU.elim y x] at hyv
          exact ⟨x, Set.mem_univ x, hxu, hyv⟩⟩,
        @isClosed_univ _ t⟩
    exact le_iSup (fun s : LTSeries (@IrreducibleCloseds (Set.univ : Set (CP 0)) t) =>
      (s.length : WithBot ℕ∞)) (RelSeries.singleton _ ic)
  exact le_antisymm hle hge

/-- The Fermat homogeneous polynomial `∑_{i=0}^N X_i^m` in `ℂ[X_0, …, X_N]`. -/
noncomputable def fermatPoly (N m : ℕ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ i : Fin (N + 1), (MvPolynomial.X i) ^ m

lemma fermatPoly_isHomogeneous (N m : ℕ) : (fermatPoly N m).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow m

/-- Every Fermat hypersurface `V_+(∑ X_i^m) ⊆ ℂℙ^N` (`N ≥ 1`, `m ≥ 1`) is a smooth projective
variety of dimension `N - 1`. -/
noncomputable def fermatHypersurface {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    SmoothProjectiveVariety N (N - 1) :=
  SmoothProjectiveVariety.hypersurface hN (fermatPoly N m) (fermatPoly_isHomogeneous N m)
    fun z hz _ => by
      have hex : ∃ i : Fin (N + 1), z i ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      let proj : Fin (N + 1) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ) :=
        fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i
      have hderiv :
          HasFDerivAt (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v (fermatPoly N m))
            (∑ i : Fin (N + 1), ((m : ℂ) * (z i) ^ (m - 1)) • proj i) z := by
        have hfun :
            (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v (fermatPoly N m)) =
              fun v => ∑ i : Fin (N + 1), (v i) ^ m := by
          ext v
          simp [fermatPoly]
        rw [hfun]
        have hterm : ∀ i : Fin (N + 1),
            HasFDerivAt (fun v : Fin (N + 1) → ℂ => (v i) ^ m)
              (((m : ℂ) * (z i) ^ (m - 1)) • proj i) z := by
          intro i
          have hp : HasFDerivAt (fun v : Fin (N + 1) → ℂ => v i) (proj i) z :=
            (proj i).hasFDerivAt
          simpa [smul_eq_mul] using hp.pow m
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      rw [hderiv.fderiv]
      intro hzero
      have heval := congrArg (fun L => L (Pi.single i₀ (1 : ℂ))) hzero
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, proj,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at heval
      change (∑ i : Fin (N + 1),
          (m : ℂ) * z i ^ (m - 1) * (Pi.single i₀ (1 : ℂ) : Fin (N + 1) → ℂ) i) = 0 at heval
      have hsum :
          (∑ i : Fin (N + 1),
              (m : ℂ) * z i ^ (m - 1) * (Pi.single i₀ (1 : ℂ) : Fin (N + 1) → ℂ) i) =
            (m : ℂ) * z i₀ ^ (m - 1) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hmem
          exact (hmem (Finset.mem_univ i₀)).elim
      rw [hsum] at heval
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzpow : z i₀ ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hi₀
      exact mul_ne_zero hm0 hzpow heval

/-- The Fermat sextic fourfold `∑_{i=0}^5 X_i^6 = 0` in `ℂℙ^5` as a `SmoothProjectiveVariety 5 4`. -/
noncomputable def fermatSexticFourfold : SmoothProjectiveVariety 5 4 :=
  fermatHypersurface (N := 5) (m := 6) (by omega) (by omega)

end HodgeStatement

