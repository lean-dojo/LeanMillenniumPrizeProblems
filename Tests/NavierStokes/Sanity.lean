import Problems.NavierStokes.Millennium
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Navier–Stokes: sanity checks

Compiled checks for the Navier–Stokes formalization in `Problems/NavierStokes/`.

1. **Non-vacuity (`zeroGlobalSmoothSolution`, `zero_solution_wholeSpace_exists`,
   `zero_solution_periodic_exists`):** the zero velocity/pressure field `(u = 0, p = 0)` is a
   `GlobalSmoothSolution` for every viscosity `ν > 0` with zero initial velocity and zero force,
   satisfying `SmoothSolutionFields`, `FiniteEnergy`, `PeriodicSolutionFields`, and
   `SmoothPeriodicSolutionFields`.
2. **Sharpness of `FiniteEnergy` (`constE1Velocity_not_finiteEnergy`,
   `constE1_not_smoothRapidDecayInitial`):** the nonzero constant flow `u ≡ e₁` solves the PDE
   smoothly and periodically on `ℝ³ × [0,∞)`, yet fails both `FiniteEnergy` and
   `SmoothRapidDecayInitial` on `ℝ³`.
3. **Boundary-failure certificate for the Bochner junk-zero trap
   (`constE1_energy_integral_eq_zero`, `constE1_unguardedFiniteEnergy`,
   `boundaryFailureCert_hasFiniteIntegral_loadBearing`):** Mathlib's Bochner integral assigns `0` to
   non-integrable functions, so `energy_integral constE1Velocity t = 0` for all `t`.  If the
   `HasFiniteIntegral` guard were dropped from `FiniteEnergy`, the non-decaying constant flow
   `u ≡ e₁` would vacuously pass the bare Bochner integral bound `< C`, proving formally that
   `HasFiniteIntegral` is load-bearing.
4. **Smoothness order (`smooth_order_lt_analytic`, `smoothNonAnalyticPressure_smooth`,
   `smoothNonAnalyticPressure_not_analyticOn`, `smoothNonAnalyticVelocity_smooth`,
   `smoothNonAnalyticVelocity_not_analyticOn`):** the smoothness predicates in `Equations.lean` use
   `C^∞` (`(⊤ : ℕ∞)`) rather than real-analytic `C^ω` (`(⊤ : WithTop ℕ∞)`), witnessed concretely on
   `global_spacetime_domain 3` by `expNegInvGlue (t - 1)`.
5. **Zero-force, divergence-free, initial-condition, domain, and axiom checks:** concrete
   divergence-free (`rotationalInitial_divergenceFree`) and non-divergence-free
   (`radialInitial_not_divergenceFree`) fields, initial-time boundary vs. open interior domain
   membership, admissibility of zero force, and `#guard_msgs` axiom audits verifying strictly
   standard axioms.

Everything here is `sorry`-free and is built by `lake build` (library `Tests`).
-/

-- `open` must happen before entering `Tests.NavierStokes.Sanity`: inside it, `NavierStokes` would
-- resolve to `Tests.NavierStokes` rather than to the root namespace.
open NavierStokes NavierStokesOnR3 NavierStokesPeriodic
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Tests.NavierStokes.Sanity

/-! ## Elementary partial-derivative helpers -/

/-- Any constant scalar function on `ℝⁿ` has zero partial derivatives. -/
theorem partial_deriv_const {n : ℕ} (i : Fin n) (c : ℝ) (x : EuclideanCoordinateSpace ℝ n) :
    partial_deriv (n := n) i (fun _ => c) x = 0 := by
  simp [partial_deriv]

/-- Partial derivative of a coordinate projection `y ↦ y j` in direction `i` is `δ_{i,j}`. -/
theorem partial_deriv_coord {n : ℕ} (i j : Fin n) (x : EuclideanCoordinateSpace ℝ n) :
    partial_deriv (n := n) i (fun y => y j) x = if j = i then 1 else 0 := by
  have hproj : (fun y : EuclideanCoordinateSpace ℝ n => y j) =
      ⇑(EuclideanSpace.proj (𝕜 := ℝ) j) := rfl
  rw [partial_deriv, hproj, (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.fderiv]
  simp [standard_basis_apply]

/-! ## 1. Non-vacuity: the zero velocity/pressure solution -/

/-- Zero initial velocity field on `ℝ³`. -/
def zeroInitialVelocity : InitialVelocity := fun _ => 0

/-- Zero velocity field on spacetime `ℝ⁴`. -/
def zeroVelocity : VelocityField 3 := fun _ => 0

/-- Zero pressure field on spacetime `ℝ⁴`. -/
def zeroPressure : PressureField 3 := fun _ => 0

/-- Zero external force field on spacetime `ℝ⁴`. -/
def zeroForce : ForceField 3 := fun _ => 0

/-- The zero initial velocity field is divergence-free. -/
theorem zeroInitialVelocity_divergenceFree : DivergenceFreeInitial zeroInitialVelocity := by
  intro x
  simp [zeroInitialVelocity, partial_deriv_const]

/-- Every iterated spatial derivative of `zeroInitialVelocity` vanishes. -/
@[simp] theorem spatial_derivative_vector_zero (α : List (Fin 3)) (x : Space3) :
    spatial_derivative_vector zeroInitialVelocity α x = 0 := by
  ext i
  simp only [spatial_derivative_vector, EuclideanCoordinateSpace.of_fun_apply]
  change iterated_partial_deriv (n := 3) α (0 : Space3 → ℝ) x = 0
  exact iterated_partial_deriv_zero α x

/-- The zero initial velocity field satisfies Fefferman's rapid-decay condition (4). -/
theorem zeroInitialVelocity_smoothRapidDecay : SmoothRapidDecayInitial zeroInitialVelocity := by
  refine ⟨?_, ?_⟩
  · change ContDiff ℝ (⊤ : ℕ∞) (fun _ : Space3 => (0 : Space3))
    exact contDiff_const
  · intro α K
    refine ⟨1, one_pos, fun x => ?_⟩
    rw [spatial_derivative_vector_zero, norm_zero]
    positivity

/-- The zero initial velocity field is periodic (condition (8)). -/
theorem zeroInitialVelocity_periodic : PeriodicInitial zeroInitialVelocity := by
  intro x i n
  rfl

/-- The zero velocity field is smooth on `ℝ³ × [0,∞)`. -/
theorem zeroVelocity_smooth : velocity_smooth_on_global_spacetime_domain zeroVelocity :=
  contDiffOn_const

/-- The zero pressure field is smooth on `ℝ³ × [0,∞)`. -/
theorem zeroPressure_smooth : pressure_smooth_on_global_spacetime_domain zeroPressure :=
  contDiffOn_const

/-- The zero fields satisfy Fefferman's smoothness condition (6). -/
theorem zero_smoothSolutionFields : SmoothSolutionFields zeroVelocity zeroPressure :=
  ⟨zeroVelocity_smooth, zeroPressure_smooth⟩

/-- The energy integral of the zero velocity field vanishes at every time `t`. -/
theorem zero_energy_integral (t : ℝ) : energy_integral zeroVelocity t = 0 := by
  simp [energy_integral, zeroVelocity]

/-- The zero velocity field satisfies Fefferman's bounded-energy condition (7). -/
theorem zeroVelocity_finiteEnergy : FiniteEnergy zeroVelocity := by
  refine ⟨1, one_pos, fun t _ht => ⟨?_, ?_⟩⟩
  · have hfun : (fun x : Space3 => ∑ i : Fin 3, (zeroVelocity (spacetime_point t x) i) ^ 2) =
        (0 : Space3 → ℝ) := by
      funext x
      simp [zeroVelocity]
    rw [hfun]
    exact hasFiniteIntegral_zero Space3 volume
  · rw [zero_energy_integral]
    exact one_pos

/-- Concrete global smooth Navier–Stokes solution `(u = 0, p = 0)` for any viscosity `ν > 0`. -/
noncomputable def zeroGlobalSmoothSolution (ν : ℝ) (hν : ν > 0) :
    GlobalSmoothSolution
      (equations ν hν zeroInitialVelocity zeroInitialVelocity_divergenceFree zeroForce) where
  velocity := zeroVelocity
  pressure := zeroPressure
  momentum_equation := by
    intro x _hx
    ext i
    have hp : zeroPressure = fun _ : Spacetime3 => (0 : ℝ) := rfl
    simp [material_derivative, pressure_gradient, viscous_term, equations,
      zeroVelocity, hp, zeroForce, partial_deriv_const]
  incompressible := by
    intro x _hx
    simp [divergence_free_at, divergence, zeroVelocity, partial_deriv_const]
  initial_condition := by
    intro x
    rfl
  velocity_smooth := zeroVelocity_smooth
  pressure_smooth := zeroPressure_smooth

/-- Non-vacuity witness for Fefferman's whole-space solution predicate: `(0, 0)` is a global
smooth finite-energy solution for every viscosity `ν > 0`. -/
theorem zero_solution_wholeSpace_exists (ν : ℝ) (hν : ν > 0) :
    ∃ sol : GlobalSmoothSolution
        (equations ν hν zeroInitialVelocity zeroInitialVelocity_divergenceFree zeroForce),
      SmoothSolutionFields sol.velocity sol.pressure ∧ FiniteEnergy sol.velocity :=
  ⟨zeroGlobalSmoothSolution ν hν, zero_smoothSolutionFields, zeroVelocity_finiteEnergy⟩

/-- Non-vacuity witness for Fefferman's periodic solution predicate: `(0, 0)` is a global
smooth periodic solution for every viscosity `ν > 0`. -/
theorem zero_solution_periodic_exists (ν : ℝ) (hν : ν > 0) :
    ∃ sol : GlobalSmoothSolution
        (equations ν hν zeroInitialVelocity zeroInitialVelocity_divergenceFree zeroForce),
      PeriodicSolutionFields sol.velocity sol.pressure ∧
        SmoothPeriodicSolutionFields sol.velocity sol.pressure :=
  ⟨zeroGlobalSmoothSolution ν hν,
    ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩,
    ⟨zeroVelocity_smooth, zeroPressure_smooth⟩⟩

/-! ## 2. Sharpness: nonzero constant velocity field fails `FiniteEnergy` -/

/-- Constant initial velocity field `u₀ ≡ e₁` on `ℝ³`. -/
noncomputable def constE1Initial : InitialVelocity :=
  fun _ => standard_basis (n := 3) 0

/-- Constant velocity field `u ≡ e₁` on spacetime `ℝ⁴`. -/
noncomputable def constE1Velocity : VelocityField 3 :=
  fun _ => standard_basis (n := 3) 0

/-- The constant flow `u ≡ e₁` is nonzero. -/
theorem constE1Velocity_ne_zero : constE1Velocity ≠ 0 := by
  intro h
  have h0 : constE1Velocity 0 0 = (0 : VelocityField 3) 0 0 :=
    congrArg (fun v : VelocityField 3 => v 0 0) h
  simp [constE1Velocity] at h0

/-- The constant initial velocity field `u₀ ≡ e₁` is divergence-free. -/
theorem constE1Initial_divergenceFree : DivergenceFreeInitial constE1Initial := by
  intro x
  simp [constE1Initial, partial_deriv_const]

/-- Pointwise squared norm of `u ≡ e₁` is identically `1`. -/
theorem constE1_sq_sum (t : ℝ) (x : Space3) :
    (∑ i : Fin 3, (constE1Velocity (spacetime_point t x) i) ^ 2) = 1 := by
  simp [constE1Velocity]

/-- Ambient Lebesgue measure on `ℝ³` has infinite total volume. -/
theorem volume_univ_space3 : (volume : Measure Space3) Set.univ = ∞ :=
  measure_univ_of_isAddLeftInvariant volume

/-- The constant function `1` on `ℝ³` does not have finite Lebesgue integral. -/
theorem not_hasFiniteIntegral_const_one_space3 :
    ¬ HasFiniteIntegral (fun _ : Space3 => (1 : ℝ)) (volume : Measure Space3) := by
  rw [hasFiniteIntegral_const_iff_isFiniteMeasure one_ne_zero]
  exact not_isFiniteMeasure_iff.mpr volume_univ_space3

/-- The energy integrand of `u ≡ e₁` does not have finite integral at any time `t`. -/
theorem not_hasFiniteIntegral_constE1 (t : ℝ) :
    ¬ HasFiniteIntegral
      (fun x : Space3 => ∑ i : Fin 3, (constE1Velocity (spacetime_point t x) i) ^ 2) := by
  have hfun :
      (fun x : Space3 => ∑ i : Fin 3, (constE1Velocity (spacetime_point t x) i) ^ 2) =
        fun _ : Space3 => (1 : ℝ) := by
    funext x
    exact constE1_sq_sum t x
  rw [hfun]
  exact not_hasFiniteIntegral_const_one_space3

/-- Sharpness of `FiniteEnergy`: the non-decaying constant velocity field `u ≡ e₁` is rejected. -/
theorem constE1Velocity_not_finiteEnergy : ¬ FiniteEnergy constE1Velocity := by
  rintro ⟨C, _hC, hbound⟩
  exact not_hasFiniteIntegral_constE1 0 (hbound 0 le_rfl).1

/-- Sharpness of `SmoothRapidDecayInitial`: the constant field `u₀ ≡ e₁` fails rapid decay (4). -/
theorem constE1_not_smoothRapidDecayInitial : ¬ SmoothRapidDecayInitial constE1Initial := by
  rintro ⟨_hsmooth, hdecay⟩
  obtain ⟨C, hC, hbound⟩ := hdecay [] 1
  let x : Space3 := C • standard_basis (n := 3) 0
  have hxnorm : ‖x‖ = C := by
    simp [x, norm_smul, Real.norm_eq_abs, abs_of_pos hC, standard_basis]
  have hvec : spatial_derivative_vector constE1Initial [] x = standard_basis (n := 3) 0 := by
    ext i
    simp [spatial_derivative_vector, iterated_partial_deriv, constE1Initial]
  have h1 : ‖spatial_derivative_vector constE1Initial [] x‖ = 1 := by
    rw [hvec]
    simp [standard_basis]
  have hle := hbound x
  rw [h1, hxnorm, pow_one] at hle
  have hpos : 0 < 1 + C := by linarith
  have hmul : 1 * (1 + C) ≤ C := (le_div_iff₀ hpos).mp hle
  linarith

/-- The constant flow `(u ≡ e₁, p = 0)` IS a smooth global solution of Navier–Stokes with zero
force and initial data `u₀ ≡ e₁` (and is periodic, so it is a legitimate periodic solution on
`ℝ³/ℤ³` while failing `FiniteEnergy` on `ℝ³`). -/
noncomputable def constE1GlobalSmoothSolution (ν : ℝ) (hν : ν > 0) :
    GlobalSmoothSolution
      (equations ν hν constE1Initial constE1Initial_divergenceFree zeroForce) where
  velocity := constE1Velocity
  pressure := zeroPressure
  momentum_equation := by
    intro x _hx
    ext i
    have hp : zeroPressure = fun _ : Spacetime3 => (0 : ℝ) := rfl
    simp [material_derivative, pressure_gradient, viscous_term, equations,
      constE1Velocity, hp, zeroForce, partial_deriv_const]
  incompressible := by
    intro x _hx
    simp [divergence_free_at, divergence, constE1Velocity, partial_deriv_const]
  initial_condition := by
    intro x
    rfl
  velocity_smooth := contDiffOn_const
  pressure_smooth := zeroPressure_smooth

/-- On the torus `ℝ³/ℤ³`, the constant flow `(u ≡ e₁, p = 0)` satisfies periodicity (10). -/
theorem constE1_periodicSolutionFields : PeriodicSolutionFields constE1Velocity zeroPressure :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

/-! ## 3. Boundary-failure certificate: guarding the Bochner junk-zero trap -/

/-- Weakened version of `FiniteEnergy` obtained by dropping the `HasFiniteIntegral` guard and
keeping only the bare Bochner integral bound `energy_integral u t < C`. -/
def UnguardedFiniteEnergy (u : VelocityField 3) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t → energy_integral u t < C

/-- `FiniteEnergy` implies `UnguardedFiniteEnergy`. -/
theorem finiteEnergy_imp_unguarded {u : VelocityField 3} (h : FiniteEnergy u) :
    UnguardedFiniteEnergy u := by
  rcases h with ⟨C, hC, hbound⟩
  exact ⟨C, hC, fun t ht => (hbound t ht).2⟩

/-- The energy integrand of `u ≡ e₁` is not `Integrable` on `ℝ³`. -/
theorem not_integrable_constE1 (t : ℝ) :
    ¬ Integrable
      (fun x : Space3 => ∑ i : Fin 3, (constE1Velocity (spacetime_point t x) i) ^ 2) :=
  fun h => not_hasFiniteIntegral_constE1 t h.hasFiniteIntegral

/-- Bochner junk value: because the integrand is identically `1` and hence non-integrable on `ℝ³`,
Mathlib's Bochner integral `energy_integral constE1Velocity t` evaluates to `0` for every `t`. -/
theorem constE1_energy_integral_eq_zero (t : ℝ) : energy_integral constE1Velocity t = 0 :=
  MeasureTheory.integral_undef (not_integrable_constE1 t)

/-- Without the `HasFiniteIntegral` guard, the non-decaying constant flow `u ≡ e₁` vacuously
satisfies the bare Bochner integral bound. -/
theorem constE1_unguardedFiniteEnergy : UnguardedFiniteEnergy constE1Velocity := by
  refine ⟨1, one_pos, fun t _ht => ?_⟩
  rw [constE1_energy_integral_eq_zero]
  exact one_pos

/-- **Boundary-failure certificate:** dropping `HasFiniteIntegral` from `FiniteEnergy` breaks
soundness.  For every viscosity `ν > 0`, the nonzero constant flow `(u ≡ e₁, p = 0)` is a
`GlobalSmoothSolution` satisfying `SmoothSolutionFields` and `UnguardedFiniteEnergy` (via Mathlib's
Bochner junk-zero value), yet fails the guarded `FiniteEnergy` condition. -/
theorem boundaryFailureCert_hasFiniteIntegral_loadBearing (ν : ℝ) (hν : ν > 0) :
    ∃ sol : GlobalSmoothSolution
        (equations ν hν constE1Initial constE1Initial_divergenceFree zeroForce),
      sol.velocity ≠ 0 ∧
        SmoothSolutionFields sol.velocity sol.pressure ∧
        UnguardedFiniteEnergy sol.velocity ∧
        ¬ FiniteEnergy sol.velocity :=
  ⟨constE1GlobalSmoothSolution ν hν,
    constE1Velocity_ne_zero,
    GlobalSmoothSolution.smooth_fields (constE1GlobalSmoothSolution ν hν),
    constE1_unguardedFiniteEnergy,
    constE1Velocity_not_finiteEnergy⟩

/-! ## 4. Smoothness order: `C^∞` vs. real-analytic `C^ω` -/

/-- The smoothness order `(⊤ : ℕ∞)` (`C^∞`) used in `Problems/NavierStokes/Equations.lean` is
strictly below real-analyticity `(⊤ : WithTop ℕ∞)` (`C^ω`). -/
theorem smooth_order_lt_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) < (⊤ : WithTop ℕ∞) :=
  WithTop.coe_lt_top ⊤

/-- Consequently `((⊤ : ℕ∞) : WithTop ℕ∞) ≠ (⊤ : WithTop ℕ∞)`. -/
theorem smooth_order_ne_analytic : ((⊤ : ℕ∞) : WithTop ℕ∞) ≠ (⊤ : WithTop ℕ∞) :=
  WithTop.coe_ne_top

/-- A `C^∞`, non-analytic pressure field on `ℝ³ × [0,∞)` whose flat-to-positive transition occurs at
`t = 1`, strictly in the interior of `global_spacetime_domain 3`. -/
noncomputable def smoothNonAnalyticPressure : PressureField 3 :=
  fun x => expNegInvGlue (x 0 - 1)

/-- Corresponding `C^∞`, non-analytic velocity field on `ℝ³ × [0,∞)`. -/
noncomputable def smoothNonAnalyticVelocity : VelocityField 3 :=
  fun x => expNegInvGlue (x 0 - 1) • standard_basis (n := 3) 0

/-- `smoothNonAnalyticPressure` satisfies `pressure_smooth_on_global_spacetime_domain` (`C^∞`). -/
theorem smoothNonAnalyticPressure_smooth :
    pressure_smooth_on_global_spacetime_domain smoothNonAnalyticPressure := by
  have hlin : ContDiff ℝ (⊤ : ℕ∞) (fun x : Spacetime3 => x 0 - 1) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff).sub contDiff_const
  exact (expNegInvGlue.contDiff.comp hlin).contDiffOn

/-- `smoothNonAnalyticVelocity` satisfies `velocity_smooth_on_global_spacetime_domain` (`C^∞`). -/
theorem smoothNonAnalyticVelocity_smooth :
    velocity_smooth_on_global_spacetime_domain smoothNonAnalyticVelocity :=
  smoothNonAnalyticPressure_smooth.smul (contDiffOn_const (c := standard_basis (n := 3) 0))

/-- The closed half-space `global_spacetime_domain 3` is a neighborhood of `spacetime_point 1 0`. -/
theorem global_spacetime_domain_mem_nhds_one :
    global_spacetime_domain 3 ∈ 𝓝 (spacetime_point 1 (0 : Space3)) := by
  have hopen : IsOpen (interior_spacetime_domain 3) := by
    have hcont : Continuous (fun y : Spacetime3 => y 0) :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
    exact isOpen_Ioi.preimage hcont
  have hmem : spacetime_point 1 (0 : Space3) ∈ interior_spacetime_domain 3 := by
    show (0 : ℝ) < (spacetime_point 1 (0 : Space3)) 0
    simp [spacetime_point]
  exact Filter.mem_of_superset (hopen.mem_nhds hmem) (interior_spacetime_domain_subset 3)

/-- `smoothNonAnalyticPressure` is NOT real-analytic on `global_spacetime_domain 3`: requiring
`(⊤ : WithTop ℕ∞)` (`ω`) instead of `(⊤ : ℕ∞)` (`∞`) would reject genuine `C^∞` pressure fields. -/
theorem smoothNonAnalyticPressure_not_analyticOn :
    ¬ ContDiffOn ℝ (⊤ : WithTop ℕ∞) smoothNonAnalyticPressure (global_spacetime_domain 3) := by
  intro hω
  have hat : ContDiffAt ℝ (⊤ : WithTop ℕ∞) smoothNonAnalyticPressure
      (spacetime_point 1 (0 : Space3)) :=
    hω.contDiffAt global_spacetime_domain_mem_nhds_one
  have han : AnalyticAt ℝ smoothNonAnalyticPressure (spacetime_point 1 (0 : Space3)) :=
    hat.analyticAt
  let γ : ℝ → Spacetime3 := fun s => s • standard_basis (n := 4) 0 + spacetime_point 1 (0 : Space3)
  have hγ0 : γ 0 = spacetime_point 1 (0 : Space3) := by
    simp [γ]
  have hγ_an : AnalyticAt ℝ γ 0 := by
    have hsmul : AnalyticAt ℝ (fun s : ℝ => s • standard_basis (n := 4) 0) 0 :=
      (ContinuousLinearMap.smulRight (ContinuousLinearMap.id ℝ ℝ)
        (standard_basis (n := 4) 0)).analyticAt 0
    exact hsmul.add analyticAt_const
  have hcomp : AnalyticAt ℝ (smoothNonAnalyticPressure ∘ γ) 0 := by
    rw [← hγ0] at han
    exact han.comp hγ_an
  have heq : smoothNonAnalyticPressure ∘ γ = expNegInvGlue := by
    funext s
    simp [Function.comp, smoothNonAnalyticPressure, γ, spacetime_point]
  rw [heq] at hcomp
  exact expNegInvGlue.not_analyticAt_zero hcomp

/-- `smoothNonAnalyticVelocity` is likewise NOT real-analytic on `global_spacetime_domain 3`. -/
theorem smoothNonAnalyticVelocity_not_analyticOn :
    ¬ ContDiffOn ℝ (⊤ : WithTop ℕ∞) smoothNonAnalyticVelocity (global_spacetime_domain 3) := by
  intro hω
  apply smoothNonAnalyticPressure_not_analyticOn
  have hcomp : ContDiffOn ℝ (⊤ : WithTop ℕ∞)
      (fun x : Spacetime3 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
        (smoothNonAnalyticVelocity x))
      (global_spacetime_domain 3) :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.contDiffOn).comp hω
      (fun _ _ => Set.mem_univ _)
  have heq :
      (fun x : Spacetime3 => (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3))
        (smoothNonAnalyticVelocity x)) = smoothNonAnalyticPressure := by
    funext x
    simp [smoothNonAnalyticVelocity, smoothNonAnalyticPressure]
  rwa [heq] at hcomp

/-! ## 5. Zero-force, divergence-free, initial-condition & domain sanity -/

/-- A nontrivial linear shear/rotation initial field `u₀(x₀, x₁, x₂) = (x₁, -x₀, 0)`. -/
noncomputable def rotationalInitial : InitialVelocity :=
  fun x => EuclideanCoordinateSpace.of_fun (𝕜 := ℝ) (n := 3)
    (fun i => if i = 0 then x 1 else if i = 1 then -x 0 else 0)

/-- The rotational initial velocity field is divergence-free. -/
theorem rotationalInitial_divergenceFree : DivergenceFreeInitial rotationalInitial := by
  intro x
  rw [Fin.sum_univ_three]
  have h0 : partial_deriv (n := 3) 0 (fun y => rotationalInitial y 0) x = 0 := by
    have hf : (fun y : Space3 => rotationalInitial y 0) = fun y => y 1 := by
      funext y; simp [rotationalInitial]
    rw [hf, partial_deriv_coord]
    simp
  have h1 : partial_deriv (n := 3) 1 (fun y => rotationalInitial y 1) x = 0 := by
    have hf : (fun y : Space3 => rotationalInitial y 1) = fun y => -(y 0) := by
      funext y; simp [rotationalInitial]
    have hproj : (fun y : Space3 => -(y 0)) = ⇑(-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)) := rfl
    rw [hf, partial_deriv, hproj, (-EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasFDerivAt.fderiv]
    simp [standard_basis_apply]
  have h2 : partial_deriv (n := 3) 2 (fun y => rotationalInitial y 2) x = 0 := by
    have hf : (fun y : Space3 => rotationalInitial y 2) = fun _ => (0 : ℝ) := by
      funext y; simp [rotationalInitial]
    rw [hf, partial_deriv_const]
  rw [h0, h1, h2]
  norm_num

/-- Radial dilation field `u₀(x) = x`, which has constant divergence `3`. -/
def radialInitial : InitialVelocity := fun x => x

/-- The divergence of the radial dilation field `u₀(x) = x` equals `3` everywhere. -/
theorem radialInitial_div (x : Space3) :
    (∑ i : Fin 3, partial_deriv (n := 3) i (fun y => radialInitial y i) x) = 3 := by
  have hterm : ∀ i : Fin 3, partial_deriv (n := 3) i (fun y => radialInitial y i) x = 1 := by
    intro i
    simp [radialInitial, partial_deriv_coord]
  simp [hterm]

/-- Sharpness of `DivergenceFreeInitial`: the radial field `u₀(x) = x` is rejected. -/
theorem radialInitial_not_divergenceFree : ¬ DivergenceFreeInitial radialInitial := by
  intro h
  have h0 := h 0
  rw [radialInitial_div] at h0
  norm_num at h0

/-- Zero force satisfies Fefferman's whole-space forcing decay hypothesis (5). -/
theorem zeroForce_admissible_wholeSpace : SmoothRapidDecayForce zeroForce :=
  zero_force_smooth_rapid_decay

/-- Zero force satisfies Fefferman's periodic forcing hypotheses (8) and (9). -/
theorem zeroForce_admissible_periodic :
    PeriodicForce zeroForce ∧ PeriodicForceDecay zeroForce :=
  ⟨zero_force_periodic, zero_force_periodic_decay⟩

/-- The initial-time slice `t = 0` lies in the closed half-space `global_spacetime_domain 3`. -/
theorem spacetime_point_zero_mem_global (x : Space3) :
    spacetime_point 0 x ∈ global_spacetime_domain 3 := by
  show (0 : ℝ) ≤ (spacetime_point 0 x) 0
  simp [spacetime_point]

/-- The initial-time slice `t = 0` is excluded from `interior_spacetime_domain 3`, where ambient
Fréchet derivatives are evaluated. -/
theorem spacetime_point_zero_not_mem_interior (x : Space3) :
    spacetime_point 0 x ∉ interior_spacetime_domain 3 := by
  show ¬ ((0 : ℝ) < (spacetime_point 0 x) 0)
  simp [spacetime_point]

/-- Strictly positive times lie in `interior_spacetime_domain 3`. -/
theorem spacetime_point_pos_mem_interior {t : ℝ} (ht : 0 < t) (x : Space3) :
    spacetime_point t x ∈ interior_spacetime_domain 3 := by
  show (0 : ℝ) < (spacetime_point t x) 0
  simpa [spacetime_point] using ht

/-- Initial condition sanity check: `zeroGlobalSmoothSolution` recovers `u₀` at `t = 0`. -/
theorem zeroGlobalSmoothSolution_initial_condition (ν : ℝ) (hν : ν > 0) (x : Space3) :
    (zeroGlobalSmoothSolution ν hν).velocity (spacetime_point 0 x) = zeroInitialVelocity x :=
  (zeroGlobalSmoothSolution ν hν).initial_condition x

/-! ## Axiom audit

These fail the build if any listed declaration ever picks up `sorryAx` or a non-standard axiom. -/

/-- info: 'NavierStokes.interior_spacetime_domain_subset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokes.interior_spacetime_domain_subset

/-- info: 'NavierStokesOnR3.zero_force_smooth_rapid_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesOnR3.zero_force_smooth_rapid_decay

/-- info: 'NavierStokesOnR3.SmoothExistence.iff_finite_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesOnR3.SmoothExistence.iff_finite_energy

/-- info: 'NavierStokesOnR3.Breakdown.iff_no_finite_energy_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesOnR3.Breakdown.iff_no_finite_energy_solution

/-- info: 'NavierStokesPeriodic.zero_force_periodic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesPeriodic.zero_force_periodic

/-- info: 'NavierStokesPeriodic.zero_force_periodic_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesPeriodic.zero_force_periodic_decay

/-- info: 'NavierStokesPeriodic.SmoothExistence.iff_periodic_fields' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesPeriodic.SmoothExistence.iff_periodic_fields

/-- info: 'NavierStokesPeriodic.Breakdown.iff_no_periodic_solution' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms NavierStokesPeriodic.Breakdown.iff_no_periodic_solution

/-- info: 'Tests.NavierStokes.Sanity.zeroInitialVelocity_divergenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroInitialVelocity_divergenceFree

/-- info: 'Tests.NavierStokes.Sanity.zeroInitialVelocity_smoothRapidDecay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroInitialVelocity_smoothRapidDecay

/-- info: 'Tests.NavierStokes.Sanity.zeroVelocity_finiteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zeroVelocity_finiteEnergy

/-- info: 'Tests.NavierStokes.Sanity.zero_solution_wholeSpace_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_solution_wholeSpace_exists

/-- info: 'Tests.NavierStokes.Sanity.zero_solution_periodic_exists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms zero_solution_periodic_exists

/-- info: 'Tests.NavierStokes.Sanity.constE1Velocity_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constE1Velocity_ne_zero

/-- info: 'Tests.NavierStokes.Sanity.constE1Velocity_not_finiteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constE1Velocity_not_finiteEnergy

/-- info: 'Tests.NavierStokes.Sanity.constE1_not_smoothRapidDecayInitial' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constE1_not_smoothRapidDecayInitial

/-- info: 'Tests.NavierStokes.Sanity.constE1_energy_integral_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constE1_energy_integral_eq_zero

/-- info: 'Tests.NavierStokes.Sanity.constE1_unguardedFiniteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms constE1_unguardedFiniteEnergy

/-- info: 'Tests.NavierStokes.Sanity.boundaryFailureCert_hasFiniteIntegral_loadBearing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms boundaryFailureCert_hasFiniteIntegral_loadBearing

/-- info: 'Tests.NavierStokes.Sanity.smooth_order_lt_analytic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smooth_order_lt_analytic

/-- info: 'Tests.NavierStokes.Sanity.smoothNonAnalyticPressure_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothNonAnalyticPressure_smooth

/-- info: 'Tests.NavierStokes.Sanity.smoothNonAnalyticPressure_not_analyticOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothNonAnalyticPressure_not_analyticOn

/-- info: 'Tests.NavierStokes.Sanity.smoothNonAnalyticVelocity_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothNonAnalyticVelocity_smooth

/-- info: 'Tests.NavierStokes.Sanity.smoothNonAnalyticVelocity_not_analyticOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms smoothNonAnalyticVelocity_not_analyticOn

/-- info: 'Tests.NavierStokes.Sanity.rotationalInitial_divergenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms rotationalInitial_divergenceFree

/-- info: 'Tests.NavierStokes.Sanity.radialInitial_div' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radialInitial_div

/-- info: 'Tests.NavierStokes.Sanity.radialInitial_not_divergenceFree' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms radialInitial_not_divergenceFree

end Tests.NavierStokes.Sanity
