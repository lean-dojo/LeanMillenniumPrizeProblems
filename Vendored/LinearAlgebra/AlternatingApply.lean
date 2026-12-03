module

public import Mathlib.LinearAlgebra.Alternating.Basic
public import Mathlib.Data.FunLike.IsApply

/-!
# `IsAddApply` and `IsSMulApply` instances for `AlternatingMap`

Mathlib v4.31.0 has the type classes (`Mathlib.Data.FunLike.IsApply`) and it has
`AlternatingMap.smul_apply` / `AlternatingMap.add_apply` as `@[simp]` theorems, but it does **not**
register the corresponding instances.  v4.36.0 does, at
`Mathlib/LinearAlgebra/Alternating/Basic.lean:212` and `:279`.

Without the instances, any proof that discharges a goal of the form
`IsAddApply (M [⋀^Fin n]→ₗ[R] N) ...` — for example the `rw` chain the faithful Hodge statement uses
when proving the exterior derivative is additive — fails with `failed to synthesize instance`.  The
instances are one line each and their proofs are `rfl`, because the operations are componentwise.
-/

@[expose] public section

namespace AlternatingMap

variable {R M N ι : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M]
  [Module R N]

/-- Addition on alternating maps is componentwise. -/
instance instIsAddApply : IsAddApply (M [⋀^ι]→ₗ[R] N) (ι → M) N where
  add_apply := fun _ _ _ => rfl

/-- Scalar multiplication on alternating maps is componentwise. -/
instance instIsSMulApply {S : Type*} [Monoid S] [DistribMulAction S N] [SMulCommClass R S N] :
    IsSMulApply S (M [⋀^ι]→ₗ[R] N) (ι → M) N where
  smul_apply := fun _ _ _ => rfl

end AlternatingMap
