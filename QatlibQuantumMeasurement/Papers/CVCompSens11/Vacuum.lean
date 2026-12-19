module

public import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Vacuum checks for the two optical frames

At N=0 equations (70)–(71) give the usual vacuum Wigner function.
In dimension one the frame moment is a scalar. We use exactly the
Lebesgue measures and Fourier convention in Sections 5.1 and 5.2.
-/

open Real MeasureTheory

namespace QatlibQuantumMeasurement.Papers.CVCompSens11.Vacuum

noncomputable section

/-- The m=n=0 entry of (70)–(71). -/
@[expose] public def W (z : ℝ × ℝ) := exp (-(z.1^2+z.2^2)) / π

@[expose] public def density (z : ℝ × ℝ) := 2/π * W z ^ 2
@[expose] public def symbol (z : ℝ × ℝ) := √(π/(2*density z)) * W z

private lemma mass : (∫ z, W z ^ 2) = 1/(2*π) := by
  have he (z : ℝ × ℝ) : W z ^ 2 =
      exp (-2*z.1^2) * exp (-2*z.2^2) / π^2 := by
    rw [W,div_pow,← exp_add,← exp_nat_mul]
    push_cast
    ring_nf
  simp_rw [he]
  rw [integral_div,Measure.volume_eq_prod,integral_prod_mul (fun x => exp (-2*x^2)) (fun y => exp (-2*y^2)),
    integral_gaussian,← sq,sq_sqrt (by positivity)]
  field_simp

/-- Equations (73)–(74) do not give a probability law or an identity
frame moment. The norm also differs from one. -/
public theorem wigner_fails :
    (∫ z, density z) = 1/π^2 ∧ (∫ z, density z) ≠ 1 ∧
    (∀ z, symbol z ^ 2 = π^2/4) ∧
    (∫ z, density z * symbol z ^ 2) = 1/4 ∧ (∫ z, density z * symbol z ^ 2) ≠ 1 ∧
    (∀ (n : ℕ) (S : ℝ), 1 ≤ n → 0 < S →
      let f := 2/(π*n^2)*S
      1 < (√(π*n^2/(2*f)))^2 * S) := by
  have hm : (∫ z, density z) = 1/π^2 := by
    unfold density
    rw [integral_const_mul,mass]
    ring
  have hs (z) : symbol z ^ 2 = π^2/4 := by
    have hz : 0 < W z := by unfold W;positivity
    rw [symbol,mul_pow,sq_sqrt (by unfold density;positivity),density]
    field_simp;norm_num
  have hf : (∫ z, density z * symbol z ^ 2) = 1/4 := by
    simp_rw [hs]
    rw [integral_mul_const,hm]
    field_simp
  refine ⟨hm,?_,hs,hf,by rw [hf];norm_num,?_⟩
  · rw [hm]
    exact ne_of_lt (by rw [div_lt_one (by positivity)];nlinarith [pi_gt_three])
  · intro n S hn hS f
    have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
    have hn2 : 1 ≤ (n:ℝ)^2 := one_le_pow₀ hn'
    have h : 2 < π*n^2 := by nlinarith [pi_gt_three]
    rw [sq_sqrt (by unfold f;positivity)]
    unfold f
    field_simp
    nlinarith [sq_pos_of_pos (show 0 < π*n^2 - 2 by linarith)]

/-- The two-dimensional Fourier transform (76) of the vacuum. -/
@[expose] public def transform (u v : ℝ) := ∫ z : ℝ × ℝ, (W z:ℂ) *
  Complex.exp (-Complex.I*((u:ℂ)*z.1+(v:ℂ)*z.2))

private lemma one_axis (u : ℝ) :
    (∫ x : ℝ, Complex.exp (-1*(x:ℂ)^2 + (-Complex.I*u)*x + 0)) =
      (↑(√π) : ℂ) * ↑(exp (-(u^2)/4)) := by
  rw [integral_cexp_quadratic (b:=-1) (by simp)]
  have hs : (π:ℂ) ^ (1/2:ℂ) = (↑(√π) : ℂ) := by
    rw [sqrt_eq_rpow,Complex.ofReal_cpow pi_pos.le];norm_num
  simp only [neg_neg,div_one,hs,Complex.ofReal_exp,Complex.ofReal_div,Complex.ofReal_neg,
    Complex.ofReal_pow,Complex.ofReal_ofNat,mul_pow,neg_sq,Complex.I_sq]
  ring_nf

private lemma slice (t θ : ℝ) : transform (t*cos θ) (t*sin θ) = ↑(exp (-(t^2)/4)) := by
  let g (u x : ℝ) := Complex.exp (-1*(x:ℂ)^2 + (-Complex.I*u)*x + 0)
  have he (u v : ℝ) : transform u v = (∫ z : ℝ × ℝ, g u z.1 * g v z.2) / π := by
    rw [← integral_div]
    refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
    simp only [W,g,Complex.ofReal_div,Complex.ofReal_exp,Complex.ofReal_neg,Complex.ofReal_add,
      Complex.ofReal_pow,div_mul_eq_mul_div,← Complex.exp_add]
    ring_nf
  rw [he,Measure.volume_eq_prod,integral_prod_mul]
  unfold g
  rw [one_axis,one_axis]
  norm_cast
  have h : -((t*cos θ)^2)/4 + -((t*sin θ)^2)/4 = -t^2/4 := by
    linear_combination -(t^2)/4 * sin_sq_add_cos_sq θ
  rw [show √π * exp (-((t*cos θ)^2)/4) * (√π * exp (-((t*sin θ)^2)/4)) =
      (√π)^2 * (exp (-((t*cos θ)^2)/4) * exp (-((t*sin θ)^2)/4)) by ring,
    ← exp_add,h,sq_sqrt pi_pos.le]
  field_simp

/-- The unweighted radial integral in (79) gives the same nonunit
vacuum frame moment at every angle, hence also in (80). -/
public theorem homodyne_fails :
    (∀ θ : ℝ, (∫ t : ℝ, ‖transform (t*cos θ) (t*sin θ)‖^2) = √(2*π)) ∧
    ∀ n : ℕ, 0<n → (1/π) * (∫ θ : ℝ in Set.Icc 0 π, ∫ t : ℝ, ‖transform (t*cos θ) (t*sin θ)‖^2) ≠ 1/(n:ℝ)^2 := by
  have h (θ : ℝ) : (∫ t : ℝ, ‖transform (t*cos θ) (t*sin θ)‖^2) = √(2*π) := by
    have hs (t : ℝ) : ‖transform (t*cos θ) (t*sin θ)‖^2 = exp (-(1/2:ℝ)*t^2) := by
      rw [slice,Complex.norm_real,Real.norm_of_nonneg (exp_pos _).le,← exp_nat_mul]
      push_cast
      ring_nf
    simp_rw [hs]
    rw [integral_gaussian,show π/(1/2)=2*π by ring]
  refine ⟨h,fun n hn => ?_⟩
  simp_rw [h]
  rw [setIntegral_const,Real.volume_real_Icc_of_le pi_pos.le,sub_zero,smul_eq_mul]
  have hn : (1:ℝ) < √(2*π) := by
    nlinarith [sq_sqrt (by positivity : 0 ≤ 2*π),sqrt_nonneg (2*π),pi_gt_three]
  rw [← mul_assoc,one_div,inv_mul_cancel₀ pi_ne_zero,one_mul]
  have hs : 1 ≤ (n:ℝ) := by exact_mod_cast (show 1 ≤ n by omega)
  exact (lt_of_le_of_lt ((div_le_one (show 0 < (n:ℝ)^2 by positivity)).mpr (one_le_pow₀ hs)) hn).ne'

end
end QatlibQuantumMeasurement.Papers.CVCompSens11.Vacuum
