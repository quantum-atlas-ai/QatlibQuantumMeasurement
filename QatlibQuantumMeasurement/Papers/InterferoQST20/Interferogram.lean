module

public import QatlibQuantumMeasurement.Papers.InterferoQST20.InterferometricRecovery
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The two optical arms and the full qubit interferogram

In arXiv:2002.07446v1, Fig. 1, one arm flips the labels and the other
selects the first label with variable phase. Two balanced splitters
supply a combined amplitude factor 1/2 at the measured port.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.InterferoQST20

/-- The coherent sum of the two arms, without the scalar factor 1/2. -/
@[expose] public noncomputable def arms (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![exp (t * I),1;1,0]

/-- Detector intensity. We retain the complex embedding of the trace. -/
@[expose] public noncomputable def fringe (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) : ℂ :=
  (arms t * A * (arms t)ᴴ).trace / 4

private theorem fringe_eq (A : Matrix (Fin 2) (Fin 2) ℂ) (t : ℝ) :
    fringe A t = (2 * A 0 0 + A 1 1 + exp (t * I) * A 0 1 + star (exp (t * I)) * A 1 0)/4 := by
  have hz : star (exp (t * I)) * exp (t * I) = 1 := by
    rw [star_def,← normSq_eq_conj_mul_self,normSq_eq_norm_sq,norm_exp_ofReal_mul_I]
    norm_num
  simp only [fringe,arms,trace,Fin.sum_univ_two,mul_apply,diag_apply,conjTranspose_apply]
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,star_zero,star_one]
  linear_combination A 0 0 / 4 * hz

/-- Eq. (6) follows from the matrix in (1) and the two optical arms. -/
public theorem detector_eq6 (θ μ φ t : ℝ) :
    fringe (blochDensityMatrix θ μ (exp ((-φ : ℝ) * I))) t =
      (intensity θ μ φ t : ℂ) := by
  have hc : 2 * Real.cos (θ/2) ^ 2 = 1 + Real.cos θ := by
    have h := Real.cos_two_mul (θ/2)
    rw [show 2 * (θ/2) = θ by ring] at h
    linarith
  rw [fringe_eq]
  unfold blochDensityMatrix intensity
  simp only [Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  have e (t : ℝ) : exp ((t : ℂ) * I) = (Real.cos t : ℂ) + (Real.sin t : ℂ) * I := by
    apply Complex.ext <;> simp only [exp_ofReal_mul_I_re,exp_ofReal_mul_I_im,add_re,
      add_im,mul_re,mul_im,ofReal_re,ofReal_im,I_im,I_re] <;> ring
  rw [e t, e (-φ),Real.cos_neg,Real.sin_neg,Real.cos_sub]
  apply Complex.ext <;>
    simp only [star_def,conj_re,conj_im,mul_re,mul_im,add_re,add_im,ofReal_re,ofReal_im,
      ofReal_neg,div_eq_mul_inv,pow_two,neg_re,neg_im,I_re,I_im] <;>
    norm_num <;> first | ring1 | rw [show θ * (1/2) = θ/2 by ring]; linarith [Real.sin_sq_add_cos_sq (θ/2)]

/-- Phase averaging over a full period, Eq. (7). -/
public theorem mean_eq7 (θ μ φ : ℝ) :
    (∫ t in (0 : ℝ)..2*Real.pi, intensity θ μ φ t) / (2*Real.pi) =
      phaseAveragedIntensity θ := by
  have hg : Continuous (fun t => 2 * μ * Real.sin θ * Real.cos (t - φ)) := by fun_prop
  unfold intensity phaseAveragedIntensity
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add intervalIntegrable_const
      (hg.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_comp_sub_right Real.cos,integral_cos,
    intervalIntegral.integral_const,Real.sin_sub,Real.sin_two_pi,Real.cos_two_pi]
  simp
  field_simp

/-- A single fixed-configuration fringe determines the whole normalized
qubit matrix, including when the phase or purity parameter is unobservable.
Only equality of the trace is used. -/
public theorem one_fringe {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (ht : A.trace = B.trace) (h : ∀ t, fringe A t = fringe B t) : A = B := by
  have h0 := h 0
  have h1 := h Real.pi
  have h2 := h (Real.pi / 2)
  simp [fringe_eq,exp_pi_mul_I,exp_pi_div_two_mul_I] at h0 h1 h2
  simp [trace,Fin.sum_univ_two] at ht
  have ha : A 0 0 = B 0 0 := by linear_combination (h0 + h1) / 2 - ht
  have hb : A 1 1 = B 1 1 := by linear_combination ht - ha
  have hc : A 0 1 - A 1 0 = B 0 1 - B 1 0 := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination h2 - 2 * ha - hb
  have hd : A 0 1 = B 0 1 := by linear_combination (h0 - h1) / 4 + hc / 2
  have he : A 1 0 = B 1 0 := by linear_combination hd - hc
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ha,hb,hd,he]

end QatlibQuantumMeasurement.Papers.InterferoQST20
