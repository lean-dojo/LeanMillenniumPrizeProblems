module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.MulAction

/-!
# The quotient topology on projective space

Port of `Mathlib.Topology.Algebra.Projectivization` from Mathlib v4.36.0 into the v4.31.0 tree,
which lacks the module entirely, plus the two `ContinuousConstSMul` instances v4.31.0 does not
provide.  Needed by the faithful Hodge statement, whose variety carrier is
`Projectivization ℂ (Fin (N+1) → ℂ)` with the quotient topology.

The two support lemmas upstream states (`mk'_eq_mk'_iff`, `preimage_image_mk'`) are proved here from
Mathlib's own `Quotient.eq''` and `Units.orbitRel_nonZero_iff`, so the port adds no axioms beyond
what v4.31.0 already has.
-/

@[expose] public section


open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

-- Ported from v4.36 Mathlib.Topology.Algebra.MulAction (absent in v4.31.0)
instance SubMulAction.continuousConstSMul {M X : Type*} [TopologicalSpace X] [Monoid M]
    [MulAction M X] [ContinuousConstSMul M X] (p : SubMulAction M X) :
    ContinuousConstSMul M p :=
  ⟨fun c => ((continuous_const_smul c).comp continuous_subtype_val).subtype_mk _⟩

instance Units.continuousConstSMul_nonZero {R M : Type*} [TopologicalSpace M] [Monoid R]
    [AddCommMonoid M] [DistribMulAction R M] [ContinuousConstSMul Rˣ M] :
    ContinuousConstSMul Rˣ {x : M // x ≠ 0} :=
  inferInstanceAs (ContinuousConstSMul Rˣ (Units.nonZeroSubMul R M))

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V] [TopologicalSpace V]

omit [TopologicalSpace V] in
theorem mk'_eq_mk'_iff (v w : { v : V // v ≠ 0 }) :
    mk' K v = mk' K w ↔ ∃ a : Kˣ, a • w = v :=
  Quotient.eq''.trans (Units.orbitRel_nonZero_iff K V v w).symm

theorem preimage_image_mk' (U : Set { v : V // v ≠ 0 }) :
    mk' K ⁻¹' (mk' K '' U) = ⋃ a : Kˣ, (a • ·) '' U := by
  ext v
  simp only [Set.mem_image, Set.mem_iUnion]
  grind [mk'_eq_mk'_iff]

instance instTopologicalSpace : TopologicalSpace (ℙ K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

theorem isQuotientMap_mk' : IsQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk' : Continuous (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  continuous_quotient_mk'

variable {α : Type*} [TopologicalSpace α]
theorem continuous_iff {f : ℙ K V → α} : Continuous f ↔ Continuous (f ∘ mk' K) :=
  isQuotientMap_mk'.continuous_iff

theorem continuous_mk {f : α → V} (hf : Continuous f) (hf₀ : ∀ x, f x ≠ 0) :
    Continuous fun x => mk K (f x) (hf₀ x) :=
  continuous_mk'.comp (hf.subtype_mk hf₀)

variable [ContinuousConstSMul Kˣ V]
theorem isOpenMap_mk' : IsOpenMap (mk' K : {v : V // v ≠ 0} → ℙ K V) := fun U hU ↦ by
  rw [← isQuotientMap_mk'.isOpen_preimage, preimage_image_mk']
  exact isOpen_iUnion fun a ↦ isOpenMap_smul a U hU

theorem isOpenQuotientMap_mk' : IsOpenQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  ⟨Quotient.mk''_surjective, continuous_mk', isOpenMap_mk'⟩
end Projectivization