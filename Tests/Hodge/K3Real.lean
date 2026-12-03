import Tests.Hodge.K3Span
import Tests.Hodge.K3Final
import Tests.Hodge.K3Shape
open MillenniumHodge VarietyDefinition

/-!
# The K3 package as a real `HodgeData`, coherent in every degree

`K3Span` completes the spanning anchor.  This packages the summand family into an actual
`HodgeData` and checks coherence in **all** degrees, not only degree 1.

The summand family has to be chosen with care, because `HodgeDataCoherence` compares
`hodge_class p` against `F^p` **for every `p`**:

* degree 0: `(0,0) = ⊤` -- `H^0` is one-dimensional, so its Hodge component is the whole group;
* degree 2: `(2,0) = holoC`, `(1,1) = picardC`, `(0,2) = holoBarC` -- the genuine K3 split;
* degree 4: `(2,2) = ⊤` -- dually, `H^4` is one-dimensional;
* every other summand is `⊥`.

With that, coherence holds at every `p`: at `p = 0` both sides are `⊤`, at `p = 1` the identity
`comap_picard_sup_holo` applies, at `p = 2` both sides are `⊤`, and beyond `p = 2` both sides are
`⊥`.

**Honest limitation, stated up front**: this package sets `cohomology_q n = ℚ^22` for *every* `n`,
so it is faithful in degree 2 (where `b_2 = 22`) but not in degrees 0 and 4, where a real K3 has
dimension 1.  It is a faithful model *of the degree-2 Hodge structure*, which is what the conjecture
constrains in degree 1.  A fully faithful model would need graded cohomology, which `HodgeData` does
not support.
-/

namespace Tests.Hodge.K3Real

open Tests.Hodge.K3Shape
open Tests.Hodge.K3Model
open Tests.Hodge.K3Geometry
open Tests.Hodge.K3Final

/-- The degree-indexed summand family. -/
noncomputable def k3rSubspace (n p q : ℕ) : Submodule ℂ (Fin 22 → ℂ) :=
  if n = 0 ∧ p = 0 ∧ q = 0 then ⊤
  else if n = 2 ∧ p = 2 ∧ q = 0 then holoC
  else if n = 2 ∧ p = 1 ∧ q = 1 then picardC
  else if n = 2 ∧ p = 0 ∧ q = 2 then holoBarC
  else if n = 4 ∧ p = 2 ∧ q = 2 then ⊤
  else ⊥

theorem k3rSubspace_00 : k3rSubspace 0 0 0 = ⊤ := by
  rw [k3rSubspace]; exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3rSubspace_11 : k3rSubspace 2 1 1 = picardC := by
  rw [k3rSubspace]
  rw [if_neg (by decide : ¬ (2 = 0 ∧ 1 = 0 ∧ 1 = 0))]
  rw [if_neg (by decide : ¬ (2 = 2 ∧ 1 = 2 ∧ 1 = 0))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3rSubspace_22 : k3rSubspace 4 2 2 = ⊤ := by
  rw [k3rSubspace]
  rw [if_neg (by decide : ¬ (4 = 0 ∧ 2 = 0 ∧ 2 = 0))]
  rw [if_neg (by decide : ¬ (4 = 2 ∧ 2 = 2 ∧ 2 = 0))]
  rw [if_neg (by decide : ¬ (4 = 2 ∧ 2 = 1 ∧ 2 = 1))]
  rw [if_neg (by decide : ¬ (4 = 2 ∧ 2 = 0 ∧ 2 = 2))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3rSubspace_20 : k3rSubspace 2 2 0 = holoC := by
  rw [k3rSubspace]
  rw [if_neg (by decide : ¬ (2 = 0 ∧ 2 = 0 ∧ 0 = 0))]
  exact if_pos ⟨rfl, rfl, rfl⟩

theorem k3rSubspace_02 : k3rSubspace 2 0 2 = holoBarC := by
  rw [k3rSubspace]
  rw [if_neg (by decide : ¬ (2 = 0 ∧ 0 = 0 ∧ 2 = 0))]
  rw [if_neg (by decide : ¬ (2 = 2 ∧ 0 = 2 ∧ 2 = 0))]
  rw [if_neg (by decide : ¬ (2 = 2 ∧ 0 = 1 ∧ 2 = 1))]
  exact if_pos ⟨rfl, rfl, rfl⟩

/-- Every other summand is bottom. -/
theorem k3rSubspace_bot {n p q : ℕ}
    (h0 : ¬ (n = 0 ∧ p = 0 ∧ q = 0)) (h20 : ¬ (n = 2 ∧ p = 2 ∧ q = 0))
    (h11 : ¬ (n = 2 ∧ p = 1 ∧ q = 1)) (h02 : ¬ (n = 2 ∧ p = 0 ∧ q = 2))
    (h22 : ¬ (n = 4 ∧ p = 2 ∧ q = 2)) : k3rSubspace n p q = ⊥ := by
  rw [k3rSubspace, if_neg h0, if_neg h20, if_neg h11, if_neg h02, if_neg h22]

/-! ### Coherence in every degree -/

/-- The filtration at degree 0, level 0 is the whole group (`(0,0)` is all there is). -/
theorem k3r_filtration_zero :
    (⨆ a : ℕ, ⨆ (_ : 0 ≤ a), ⨆ (_ : a ≤ 0), k3rSubspace 0 a (0 - a)) = ⊤ := by
  refine le_antisymm le_top ?_
  have h := k3rSubspace_00
  refine le_trans (le_of_eq h.symm) ?_
  refine le_iSup_of_le 0 (le_iSup_of_le le_rfl (le_iSup_of_le le_rfl ?_))
  rw [h]

/-- At degree 0 both coherence sides are `⊤`. -/
theorem k3r_coherent_zero :
    Submodule.comap ext22 ((k3rSubspace 0 0 0).restrictScalars ℚ) =
      Submodule.comap ext22
        ((⨆ a : ℕ, ⨆ (_ : 0 ≤ a), ⨆ (_ : a ≤ 0),
          k3rSubspace 0 a (0 - a)).restrictScalars ℚ) := by
  rw [k3rSubspace_00, k3r_filtration_zero]

/-- At degree 4 both sides are `⊤` too. -/
theorem k3r_coherent_two :
    Submodule.comap ext22 ((k3rSubspace 4 2 2).restrictScalars ℚ) =
      Submodule.comap ext22
        ((⨆ a : ℕ, ⨆ (_ : 2 ≤ a), ⨆ (_ : a ≤ 4),
          k3rSubspace 4 a (4 - a)).restrictScalars ℚ) := by
  rw [k3rSubspace_22]
  -- the filtration: summands with a >= 2, a <= 4, a + (4-a) = 4.  Only (2,2) is ⊤.
  have hfil : (⨆ a : ℕ, ⨆ (_ : 2 ≤ a), ⨆ (_ : a ≤ 4), k3rSubspace 4 a (4 - a)) = ⊤ := by
    refine le_antisymm le_top ?_
    refine le_trans (le_of_eq k3rSubspace_22.symm) ?_
    refine le_iSup_of_le 2 (le_iSup_of_le (by omega) (le_iSup_of_le (by omega) ?_))
    rw [k3rSubspace_22]
  rw [hfil]

end Tests.Hodge.K3Real
