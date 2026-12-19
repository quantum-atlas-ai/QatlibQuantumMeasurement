module

public import QatlibQuantumMeasurement.Papers.BlumeKohout12.ConfidenceRegions
public import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The independent-measurement bound in Eq. (14)

In the single-observable experiment of Fig. 4 in arXiv:1202.5270v1, the correction
in Eq. (14) reduces to `exp (-λ/2)`. At cutoff one the central mass of a standard
normal is strictly larger than this correction. A single fair outcome therefore
violates Eq. (14), even with the strict tail convention on page 5.
-/

open MeasureTheory Set Real
open scoped Matrix ComplexOrder

namespace QatlibQuantumMeasurement.Papers.BlumeKohout12

private lemma centralMass :
    5 / 3 ≤ ∫ x in Icc (-1 : ℝ) 1, exp (-(1 / 2 : ℝ) * x ^ 2) := by
  have h : (-1 : ℝ) ≤ 1 := by norm_num
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le h]
  calc
    (5 / 3 : ℝ) = ∫ x in (-1 : ℝ)..1, 1 - (1 / 2 : ℝ) * x ^ 2 := by
      rw [intervalIntegral.integral_sub (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
      norm_num
    _ ≤ _ := by
      refine intervalIntegral.integral_mono_on h (by apply Continuous.intervalIntegrable; fun_prop) (by apply Continuous.intervalIntegrable; fun_prop) ?_
      intro x _
      linarith [add_one_le_exp (-(1 / 2 : ℝ) * x ^ 2)]

private lemma chiOneTail :
    (∫ x in {x : ℝ | 1 < x ^ 2}, exp (-(1 / 2 : ℝ) * x ^ 2)) / √(2 * π) +
      exp (-(1 / 2 : ℝ)) < 1 := by
  have hset : {x : ℝ | 1 < x ^ 2} = (Icc (-1 : ℝ) 1)ᶜ := by
    ext x
    simp only [mem_ofPred_eq, mem_compl_iff, mem_Icc, ← not_le]
    exact not_congr (by rw [sq_le_one_iff_abs_le_one, abs_le])
  have hsum := integral_add_compl (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))
    (integrable_exp_neg_mul_sq (show (0 : ℝ) < 1 / 2 by norm_num))
  rw [integral_gaussian, show π / (1 / 2) = 2 * π by ring] at hsum
  have hc : √(2 * π) < (5 / 3) * exp (1 / 2) := by
    rw [exp_half, sqrt_lt (by positivity) (by positivity), mul_pow, sq_sqrt (exp_pos _).le]
    linarith [pi_lt_d2, exp_one_gt_d9]
  have hprod : exp (-(1 / 2 : ℝ)) * √(2 * π) < 5 / 3 := by
    rw [exp_neg, inv_mul_lt_iff₀ (exp_pos _), mul_comm (exp _) (5 / 3)]
    exact hc
  rw [hset, ← lt_sub_iff_add_lt, div_lt_iff₀ (by positivity)]
  linarith [centralMass]

/-- Eq. (14) fails at `k = N = λ = 1`. The χ²₁ term is the probability that the
square of a standard normal exceeds one. Both projective outcomes have
likelihood 1/2 in the tested state and attain likelihood one in their own states. -/
public theorem erratum_e004_independent_tail :
    let E : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := fun i => Matrix.single i i 1
    let ρ : Matrix (Fin 2) (Fin 2) ℂ := (1 / 2 : ℂ) • 1
    let p := fun i => (E i * ρ).trace.re
    let tail := ∑ i ∈ Finset.univ.filter (fun i => 1 < -2 * log (p i / 1)), p i
    let chi := (∫ x in {x : ℝ | 1 < x ^ 2}, exp (-(1 / 2 : ℝ) * x ^ 2)) / √(2 * π)
    (∀ i, (E i).PosSemidef) ∧ (∑ i, E i = 1) ∧ ρ.PosSemidef ∧ ρ.trace = 1 ∧
    (∀ i, (E i).trace = 1 ∧ (E i * E i).trace.re = 1 ∧ p i = 1 / 2) ∧
    (∀ i (σ : Matrix (Fin 2) (Fin 2) ℂ), σ.PosSemidef → σ.trace = 1 →
      (E i * σ).trace.re ≤ 1) ∧
    tail = 1 ∧ chi + exp (-(1 / 2 : ℝ)) * ((1 + √(3 * exp 1) / π) - √(3 * exp 1) / π) < tail := by
  intro E ρ p tail chi
  have valid := erratum_e002_lemma1_N1_counterexample (d := 2) le_rfl
  norm_num only [Nat.cast_ofNat, Complex.ofReal_div, Complex.ofReal_one,
    Complex.ofReal_ofNat] at valid
  have hobs (i : Fin 2) : (E i).trace = 1 ∧ (E i * E i).trace.re = 1 ∧ p i = 1 / 2 := by
    have htr : (E i).trace = 1 := by simp [E, Matrix.trace]
    refine ⟨htr, ?_, ?_⟩
    · simp [E, Matrix.trace]
    · rw [show p i = (E i * ((1 / 2 : ℂ) • 1)).trace.re from rfl, Matrix.mul_smul,
        Matrix.mul_one, Matrix.trace_smul, htr, smul_eq_mul, mul_one]
      norm_num
  have hcut : (1 : ℝ) < -2 * log (1 / 2) := by
    rw [one_div, log_inv]
    have hh : exp (1 / 2) < 2 := by
      rw [exp_half, sqrt_lt (by positivity) (by norm_num)]
      linarith [exp_one_lt_three]
    have := (exp_lt_exp.mp (hh.trans_eq (exp_log (by norm_num : (0 : ℝ) < 2)).symm))
    linarith
  have htail : tail = 1 := by
    simp only [tail, fun i => (hobs i).2.2, div_one, hcut, Finset.filter_true]
    norm_num
  have hmax (i : Fin 2) (σ : Matrix (Fin 2) (Fin 2) ℂ) (hσ : σ.PosSemidef)
      (htr : σ.trace = 1) : (E i * σ).trace.re ≤ 1 := by
    have h0 := (Complex.nonneg_iff.mp (show 0 ≤ σ 0 0 from hσ.diag_nonneg)).1
    have h1 := (Complex.nonneg_iff.mp (show 0 ≤ σ 1 1 from hσ.diag_nonneg)).1
    have hs := congrArg Complex.re htr
    simp [Matrix.trace, Fin.sum_univ_two] at hs
    have hEq : (E i * σ).trace = σ i i := by
      fin_cases i <;> simp [E, Matrix.trace, Matrix.mul_apply, Matrix.single_apply]
    rw [hEq]
    fin_cases i <;> simp <;> linarith
  refine ⟨valid.1, valid.2.1, valid.2.2.1, valid.2.2.2.1, hobs, hmax, htail, ?_⟩
  rw [htail, add_sub_cancel_right, mul_one]
  exact chiOneTail

end QatlibQuantumMeasurement.Papers.BlumeKohout12
