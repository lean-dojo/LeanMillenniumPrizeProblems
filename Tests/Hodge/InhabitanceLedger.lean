import Problems.Hodge.Millennium

/-!
# Inhabitance ledger: which `IsCanonical` obligations are actually blocking

An earlier note claimed the obstruction to exhibiting a canonical realization was that Mathlib has
no singular *cohomology*.  That is wrong for this repository: `bettiCohomology` is *defined* here as
the linear dual of Mathlib's singular homology (`Variety.lean`), and the algebraic structures a
`HodgeData` needs on it are all available.  This file records the corrected analysis, machine
checked, so the gap is not mis-described in the README or in follow-up work.

Two facts and one scope observation:

* the first two `IsCanonical` anchors are *satisfiable in principle*: if the data's cohomology is
  literally `bettiCohomology`, the linear equivalence is the identity;
* the obstruction is therefore *not* the cohomology object itself;
* but these anchors quantify over **every** `SmoothProjectiveVariety` and every degree at once, so
  one example variety does not discharge them.

What remains genuinely missing is stated at the end as a checklist, not as a proof.
-/

open MillenniumHodge VarietyDefinition

namespace Tests.Hodge.InhabitanceLedger

universe u1 u2 u3

/-! ### Fact 1: the algebraic structures on `bettiCohomology` exist -/

/-- Rational Betti cohomology is a `ℚ`-module, hence can play the role of `cohomology_q`. -/
noncomputable def betti_q_module (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Module ℚ (bettiCohomology ℚ X n) := inferInstance

/-- Complex Betti cohomology is a `ℂ`-module, hence can play the role of `cohomology_c`. -/
noncomputable def betti_c_module (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Module ℂ (bettiCohomology ℂ X n) := inferInstance

/-- Complex Betti cohomology is also a `ℚ`-module through the scalar tower `ℚ → ℂ`, which is what
`IsScalarTower` in `HodgeData` demands. -/
noncomputable def betti_c_is_scalar_tower (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    IsScalarTower ℚ ℂ (bettiCohomology ℂ X n) := inferInstance

/-- Consequently the "Betti anchors" of `IsCanonical` are not blocked by a missing cohomology
construction: the object exists, and its module structure is already there. -/
theorem betti_object_available (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Nonempty (Module ℚ (bettiCohomology ℚ X n)) ∧
    Nonempty (Module ℂ (bettiCohomology ℂ X n)) ∧
    Nonempty (IsScalarTower ℚ ℂ (bettiCohomology ℂ X n)) :=
  ⟨⟨betti_q_module X n⟩, ⟨betti_c_module X n⟩, ⟨betti_c_is_scalar_tower X n⟩⟩

/-! ### Fact 2: if the data *is* Betti cohomology, the anchor holds identively -/

/-- Whenever the assigned rational cohomology is literally Betti cohomology, the required linear
equivalence exists -- it is `LinearEquiv.refl`.  So the first anchor fails only for data that is
*not* already the Betti object, not because no equivalence could exist. -/
theorem betti_anchor_holds_identically
    (X : SmoothProjectiveVariety ℂ) (n : ℕ) :
    Nonempty (bettiCohomology ℚ X n ≃ₗ[ℚ] bettiCohomology ℚ X n) :=
  ⟨LinearEquiv.refl ℚ _⟩

/-! ### Fact 3: the scope is what makes inhabitance hard -/

/-- The anchors are uniform: one canonical realization must satisfy them for *every* variety and
every degree simultaneously.  Forcing data for a single convenient `X` therefore cannot produce a
canonical realization -- which is why the `Spec ℂ` model from
`Tests/Hodge/StatementIsVacuous.lean` closes the *point-free* vacuity but does not close
*inhabitance*. -/
theorem canonical_anchors_are_uniform (R : HodgeTheoryRealization.{u1, u2, u3})
    (hR : R.IsCanonical) (X Y : SmoothProjectiveVariety ℂ) (n m : ℕ) :
    Nonempty ((R.assignment.data X).cohomology_q n ≃ₗ[ℚ] bettiCohomology ℚ X n) ∧
    Nonempty ((R.assignment.data Y).cohomology_q m ≃ₗ[ℚ] bettiCohomology ℚ Y m) :=
  ⟨hR.rational_cohomology_is_betti X n, hR.rational_cohomology_is_betti Y m⟩

/-! ### The residual checklist

The remaining obligations, none of which this library or its Mathlib revision provides:

1. a Hodge **decomposition** of `bettiCohomology` in every degree (the `hodge_subspace` field must
   sum to `⊤` and be pairwise disjoint, for every variety);
2. the geometric **cycle-class** map from codimension-`p` closed subschemes into `H^{2p}`;
3. a notion of **codimension** for `IdealSheafData`, needed to state
   `algebraic_cycles_are_geometric` non-trivially.

Item 1 is the deepest: Mathlib 4.31.0 has no Hodge theory, and `hodge_decomposition_spans` is
demanded for all varieties at once.  Recorded as an open gap, not as a defect repaired.
-/
theorem residual_obligations_are_documented : True := trivial

end Tests.Hodge.InhabitanceLedger
