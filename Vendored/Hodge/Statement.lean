module

public import Vendored.Hodge.ProjectiveVariety
public import Vendored.Hodge.HolomorphicDeRham
public import Vendored.Hodge.BettiCohomology

/-!
# Grothendieck's amended Generalized Hodge Conjecture and the classical Hodge Conjecture

Ported from the Apache-2.0 licensed repository `hodge-computer/statement` (commit f65f5af,
2026-12-02).  Re-based onto Mathlib v4.31.0.

`GeneralizedHodgeConjecture` is Grothendieck's 1969 amended statement in excision form;
`OrdinaryHodgeConjecture` is Deligne's Clay Millennium statement in the same form, and is derived
from the generalized one *inside Lean* by specializing `k = 2p`, `c = p`.

**What makes these faithful** (unlike the axiomatic interface this repository previously used):
there is no free data.  `BettiQ`/`BettiC` are derived-sheaf cohomology of the constant sheaves,
`hodgeComponent` is `F^p ∩ conj F^q` for the filtration built from the holomorphic de Rham complex,
and geometric coniveau is the kernel of restriction to the complement of a Zariski-closed set measured
by Zariski Krull dimension.  Nothing here is assumed.

Edits against upstream: import paths only.
-/

@[expose] public section

/-!
# Formal Statement of Grothendieck's Amended Generalized Hodge Conjecture

This module combines:
* smooth projective complex varieties `X ⊆ ℂℙ^N` and their Zariski Krull dimension
  (`HodgeStatement.ProjectiveVariety`),
* the sheaf complex of holomorphic differential forms `Ω^{•,hol}_{X^an}` on the analytic
  space `X^an` constructed via basic locally-holomorphic forms on the affine cone
  (`HodgeStatement.HolomorphicDeRham`), and
* derived sheaf cohomology, hypercohomology, excision/restriction to open complements,
  complex conjugation, and the preimage Hodge filtration (`HodgeStatement.BettiCohomology`),

to state Grothendieck's amended Generalized Hodge Conjecture (`GeneralizedHodgeConjecture`)
and derive the ordinary Hodge conjecture in excision form (`OrdinaryHodgeConjecture`) as a
direct specialization.
-/

namespace HodgeStatement

open CategoryTheory TopologicalSpace
open scoped Topology HodgeStatement

/-! ### Hodge Filtration and Hodge Components -/

/-- Packaging the holomorphic de Rham complex `Ω^{•,hol}_{X^an}` and the constant-sheaf
inclusion `ℂ_{X^an}[0] ⟶ Ω^{•,hol}_{X^an}` into a `ComplexComparison` on `X.topCat`. -/
noncomputable def holDeRhamComparison {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ComplexComparison X.topCat where
  complex := holDeRhamComplex X
  smul := holDeRhamSmul X
  toComplex := constToHolDeRham X
  toComplex_smul := constToHolDeRham_smul X

/-- The `p`-th step `F^p H^k(X^an, ℂ) ⊆ H^k(X^an, ℂ)` of the Hodge filtration, defined as
the preimage under `ι_* : H^k(X^an, ℂ) → ℍ^k(X^an, Ω^{•,hol})` of the image of hypercohomology
of the stupid truncation `σ_{≥ p} Ω^{•,hol} ↪ Ω^{•,hol}`. -/
noncomputable def hodgeFiltration {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  filtrationSubmodule (holDeRhamComparison X) k p

/-- The `(p, q)` Hodge component `H^{p,q}(X^an) := F^p H^k(X^an, ℂ) ∩ \overline{F^q H^k(X^an, ℂ)}`
inside complex Betti cohomology `H^k(X^an, ℂ)`. -/
noncomputable def hodgeComponent {N d : ℕ} (X : SmoothProjectiveVariety N d) (k p q : ℕ) :
    Submodule ℂ (BettiC X.topCat k) :=
  hodgeFiltration X k p ⊓ conjSubmodule (hodgeFiltration X k q)

/-! ### Sub-Hodge Structures, Hodge Coniveau, and Geometric Coniveau -/

/-- A rational subspace `H ⊆ H^k(X^an, ℚ)` is a **rational sub-Hodge structure** if its
complexification `H_ℂ ⊆ H^k(X^an, ℂ)` is spanned by its `(p, k - p)` pieces
`H_ℂ ∩ H^{p, k - p}(X^an)`. -/
def IsHodgeSubstructure {N d : ℕ} (X : SmoothProjectiveVariety N d) (k : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  complexify H =
    ⨆ p : Fin (k + 1), complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- A rational subspace `H ⊆ H^k(X^an, ℚ)` is a rational sub-Hodge structure of
**Hodge coniveau `≥ c`** if its complexification `H_ℂ` is spanned by its `(p, k - p)` pieces
with both `p ≥ c` and `k - p ≥ c`. -/
def HasHodgeConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  complexify H =
    ⨆ (p : Fin (k + 1)) (_ : c ≤ p.1 ∧ c ≤ k - p.1),
      complexify H ⊓ hodgeComponent X k p.1 (k - p.1)

/-- A rational subspace `H ⊆ H^k(X^an, ℚ)` has **geometric coniveau `≥ c`** if there exists a
Zariski-closed algebraic subset `Z ⊆ X` of codimension `≥ c` (expressed via Zariski Krull
dimension as `dim Z + c ≤ d` in `WithBot ℕ∞`) such that `H` lies in the kernel of the
restriction map `H^k(X^an, ℚ) → H^k(X^an \ Z, ℚ)`. -/
def HasGeometricConiveau {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)) : Prop :=
  ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
    Z ⊆ X.carrier ∧
    zariskiDim Z + (c : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
    H ≤ LinearMap.ker (bettiQRestrict X.topCat (X.complOpen Z hZ) k)

/-! ### Statements of the Generalized and Ordinary Hodge Conjectures -/

/-- **Grothendieck's Amended Generalized Hodge Conjecture** (1969):
for every smooth projective complex variety `X ⊆ ℂℙ^N` of pure dimension `d`, every
cohomological degree `k`, every coniveau `c`, and every rational sub-Hodge structure
`H ⊆ H^k(X^an, ℚ)` of Hodge coniveau `≥ c`, `H` has geometric coniveau `≥ c`. -/
def GeneralizedHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (k c : ℕ)
    (H : Submodule ℚ (BettiQ X.topCat k)),
    HasHodgeConiveau X k c H → HasGeometricConiveau X k c H

/-- **The Ordinary Hodge Conjecture** (in excision form):
for every smooth projective complex variety `X ⊆ ℂℙ^N` of pure dimension `d`, every
`p : ℕ`, and every rational Hodge class `α ∈ H^{2p}(X^an, ℚ)` whose complexification lies in
`H^{p,p}(X^an)`, there exists a Zariski-closed subset `Z ⊆ X` of codimension `≥ p` such that
`α` restricts to `0` in `H^{2p}(X^an \ Z, ℚ)`. -/
def OrdinaryHodgeConjecture : Prop :=
  ∀ {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) (α : BettiQ X.topCat (2 * p : ℕ)),
    bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p →
    ∃ (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z),
      Z ⊆ X.carrier ∧
      zariskiDim Z + (p : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) ∧
      bettiQRestrict X.topCat (X.complOpen Z hZ) (2 * p : ℕ) α = 0

/-- The Generalized Hodge Conjecture directly implies the Ordinary Hodge Conjecture
(taking `k = 2p`, `c = p`, and `H = ℚ ∙ α`). -/
theorem ordinaryHodgeConjecture_of_generalizedHodgeConjecture :
    GeneralizedHodgeConjecture → OrdinaryHodgeConjecture := by
  intro hGHC N d X p α hα
  let H : Submodule ℚ (BettiQ X.topCat (2 * p : ℕ)) := Submodule.span ℚ {α}
  have hH_le : complexify H ≤ hodgeComponent X (2 * p) p p := by
    rw [complexify, Submodule.span_le]
    rintro _ ⟨x, hx, rfl⟩
    rw [SetLike.mem_coe] at hx
    change x ∈ Submodule.span ℚ {α} at hx
    rw [Submodule.mem_span_singleton] at hx
    rcases hx with ⟨q, rfl⟩
    rw [map_smul]
    change (q : ℂ) • bettiToComplex X.topCat (2 * p : ℕ) α ∈ hodgeComponent X (2 * p) p p
    exact Submodule.smul_mem _ _ hα
  have hconiv : HasHodgeConiveau X (2 * p) p H := by
    apply le_antisymm
    · let i : Fin (2 * p + 1) := ⟨p, by omega⟩
      have hi : p ≤ i.1 ∧ p ≤ 2 * p - i.1 := by
        dsimp [i]
        omega
      refine le_trans ?_ (le_iSup₂_of_le i hi le_rfl)
      have hsub : 2 * p - i.1 = p := by
        dsimp [i]
        omega
      rw [hsub]
      exact le_inf le_rfl hH_le
    · exact iSup₂_le fun _ _ => inf_le_left
  obtain ⟨Z, hZ, hZX, hdim, hker⟩ := hGHC X (2 * p) p H hconiv
  exact ⟨Z, hZ, hZX, hdim, hker (Submodule.subset_span (Set.mem_singleton α))⟩

end HodgeStatement
