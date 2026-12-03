module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Scaling a homogeneous polynomial

Port of `MvPolynomial.IsHomogeneous.eval_smul` from Mathlib v4.36.0 into the v4.31.0 tree, where
the `IsHomogeneous` namespace stops at `rename_isHomogeneous_iff`.

Needed by the faithful Hodge statement: `ProjectiveVariety.lean` uses `hm.eval_smul c z` three times
to show a homogeneous defining polynomial vanishes on the whole `ℂ^×`-orbit, which is what makes a
Zariski-closed set well defined on projective space.
-/

@[expose] public section

namespace MvPolynomial

/-- Scaling the input of a degree `d` homogeneous polynomial by `c` scales the output by `c ^ d`. -/
lemma IsHomogeneous.eval_smul {R : Type*} {σ : Type*} [CommSemiring R] {F : MvPolynomial σ R}
    {d : ℕ} (hF : F.IsHomogeneous d) (c : R) (p : σ → R) :
    F.eval (c • p) = c ^ d * F.eval p := by
  have hdeg : ∀ s ∈ F.support, (∑ i ∈ s.support, s i) = d := by
    intro s hs
    have h := hF (Finsupp.mem_support_iff.mp hs)
    simpa [IsHomogeneous, IsWeightedHomogeneous, Finsupp.weight_apply, Finsupp.sum,
      smul_eq_mul, mul_one] using h
  rw [eval_eq, eval_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg s hs]
  ring

end MvPolynomial
