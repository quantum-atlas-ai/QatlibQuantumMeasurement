module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The isotropic Gaussian expectation in (22)

Use the standardized radial variable t = χ²/2, of gamma shape k/2.
The result is exact for this density. No limit theorem identifying
the sampling fluctuations with this Gaussian is assumed as a conclusion.
-/

open Real MeasureTheory Set

namespace QatlibQuantumMeasurement.Papers.JointSIC11

/-- Gaussian mean radius, written with the radial density after dividing
the standardized squared length by two. -/
@[expose] public noncomputable def gaussianRadius (a σ : ℝ) : ℝ :=
  ∫ t : ℝ in Ioi 0, (σ * Real.sqrt (2*t)) *
    (Real.exp (-t) * t^(a-1) / Real.Gamma a)

/-- The gamma-ratio calculation used on p. 5. -/
public theorem gaussian_radius {a : ℝ} (ha : 0 < a) (σ : ℝ) :
    gaussianRadius a σ =
      σ * Real.sqrt 2 * Real.Gamma (a+1/2) / Real.Gamma a := by
  rw [gaussianRadius,Real.Gamma_eq_integral (show 0 < a + 1/2 by positivity),
    ← integral_const_mul,← integral_div]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro t ht
  have hp : 0 < t := ht
  dsimp only
  rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2),Real.sqrt_eq_rpow t,
    show a + 1/2 - 1 = (1/2:ℝ) + (a-1) by ring,Real.rpow_add hp]
  ring

/-- Equation (22). The real space of traceless Hermitian errors has
dimension d²−1. Isotropy sets the variance in each direction to M/(d²−1). -/
public theorem hs_distance_eq22 (d : ℕ) (hd : 2 ≤ d) (M : ℝ) (hM : 0 ≤ M) :
    let k := (d : ℝ)^2 - 1
    let σ := Real.sqrt (M/k)
    0 ≤ σ ∧ k * σ^2 = M ∧
      gaussianRadius (k/2) σ =
        Real.sqrt (M/k) * (Real.sqrt 2 * Real.Gamma ((d:ℝ)^2/2)) / Real.Gamma (k/2) := by
  intro k σ
  have hk : 0 < k := by
    have h : (2 : ℝ) ≤ d := by exact_mod_cast hd
    unfold k
    nlinarith
  refine ⟨Real.sqrt_nonneg _,?_,?_⟩
  · unfold σ
    rw [Real.sq_sqrt (by positivity)]
    field_simp
  · rw [gaussian_radius (by positivity), show k/2+1/2 = (d:ℝ)^2/2 by unfold k; ring]
    simp [σ,mul_assoc]

/-- The one-, two-, and three-dimensional isotropic limits in Eq. (36)
after retaining only the directions of nonzero variance. -/
public theorem collapsed_axes_eq36 (σ : ℝ) :
    gaussianRadius (1/2) σ = Real.sqrt (2/Real.pi) * σ ∧
    gaussianRadius 1 σ = Real.sqrt (Real.pi/2) * σ ∧
    gaussianRadius (3/2) σ = 2 * Real.sqrt (2/Real.pi) * σ := by
  have h₃ : Real.Gamma (3/2) = Real.sqrt Real.pi / 2 := by
    rw [show (3/2:ℝ) = 1/2 + 1 by norm_num,Real.Gamma_add_one (by norm_num : (1/2:ℝ) ≠ 0),
      Real.Gamma_one_half_eq]
    ring
  have h₂ : Real.Gamma 2 = 1 := by
    rw [show (2:ℝ) = 1+1 by norm_num,Real.Gamma_add_one one_ne_zero,Real.Gamma_one]
    norm_num
  rw [gaussian_radius (by norm_num : (0:ℝ) < 1/2),gaussian_radius zero_lt_one,
    gaussian_radius (by norm_num : (0:ℝ) < 3/2),show (1/2:ℝ)+1/2=1 by norm_num,
    show (1:ℝ)+1/2=3/2 by norm_num,show (3/2:ℝ)+1/2=2 by norm_num,
    h₂,h₃,Real.Gamma_one_half_eq,Real.Gamma_one,Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2),
    Real.sqrt_div Real.pi_pos.le]
  have hp : 0 < Real.sqrt Real.pi := by positivity
  have ht : 0 < Real.sqrt 2 := by positivity
  refine ⟨by ring,?_,by ring⟩
  field_simp
  rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]

end QatlibQuantumMeasurement.Papers.JointSIC11
