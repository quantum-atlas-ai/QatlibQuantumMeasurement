module

public import QatlibQuantumMeasurement.Papers.DynDecohQST20.Observables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Reconstruction for the observables in (12), (25) and (26)

Equality of samples gives equality of every exponential coefficient.
The two quadratures of each off-diagonal pair then determine both entries.
Finally, the diagonal contrasts together with the trace determine every
population. This uniqueness proof applies whenever the described data
are available, independently of channel admissibility.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

private theorem pair_eq {a b c d : ℂ} (hs : b + a = d + c)
    (hi : -I * b + I * a = -I * d + I * c) : a = c ∧ b = d := by
  have e : a - b = c - d := by
    apply mul_left_cancel₀ I_ne_zero
    linear_combination hi
  constructor
  · linear_combination (hs + e) / 2
  · linear_combination (hs - e) / 2

private theorem unscale {n : ℕ} (hn : 0 < n) {a b : ℂ}
    (h : invRoot n * a = invRoot n * b) : a = b := by
  have he : invRoot n ≠ 0 := by
    apply inv_ne_zero
    exact_mod_cast (Real.sqrt_pos.mpr (show 0 < (n : ℝ) by exact_mod_cast hn)).ne'
  exact mul_left_cancel₀ he h

/-- Theorem 1. The actual 3-level settings at 4 distinct instants
identify any trace-one input. -/
public theorem theorem1_unique {a : Fin 3 → ℝ} (ha : Function.Injective a)
    (hp : ∀ i, 0 < a i) {t : Fin 4 → ℝ} (ht : Function.Injective t)
    {A B : Matrix (Fin 3) (Fin 3) ℂ} (htr : A.trace = B.trace)
    (h₁ : ∀ k, measureAt (multiplier3 a (t k)) obs3a A =
      measureAt (multiplier3 a (t k)) obs3a B)
    (h₂ : ∀ k, measureAt (multiplier3 a (t k)) obs3b A =
      measureAt (multiplier3 a (t k)) obs3b B) : A = B := by
  simp only [mean_eq15] at h₁ h₂
  have e := distinct_samples ht (with_constant ha hp) h₁
  have f := distinct_samples ht (with_constant ha hp) h₂
  have da := congrFun e 0
  have db := congrFun f 0
  simp [trace,modes3,obs3a,obs3b,Fin.sum_univ_succ] at htr da db
  have d2 : A 0 0 + A 1 1 - 2 * A 2 2 = B 0 0 + B 1 1 - 2 * B 2 2 := by
    apply unscale (n := 3) (by decide)
    linear_combination db
  have d00 : A 0 0 = B 0 0 := by linear_combination htr / 3 + d2 / 6 + da / 2
  have d11 : A 1 1 = B 1 1 := by linear_combination htr / 3 + d2 / 6 - da / 2
  have d22 : A 2 2 = B 2 2 := by linear_combination htr / 3 - d2 / 3
  have p01 : A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 := by
    apply pair_eq
    · simpa [modes3,obs3a,edge] using congrFun e 1
    · simpa [modes3,obs3b,edge] using congrFun f 1
  have p02 : A 0 2 = B 0 2 ∧ A 2 0 = B 2 0 := by
    apply pair_eq
    · simpa [modes3,obs3b,edge] using congrFun f 2
    · simpa [modes3,obs3a,edge] using congrFun e 2
  have p12 : A 1 2 = B 1 2 ∧ A 2 1 = B 2 1 := by
    apply pair_eq
    · simpa [modes3,obs3b,edge] using congrFun f 3
    · simpa [modes3,obs3a,edge] using congrFun e 3
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d00, d11, d22, p01, p02, p12]

/-- Theorem 2. The actual 4-level settings at 7 distinct instants, plus the last diagonal measurement,
identify any trace-one input. -/
public theorem theorem2_unique {a : Fin 6 → ℝ} (ha : Function.Injective a)
    (hp : ∀ i, 0 < a i) {t : Fin 7 → ℝ} (ht : Function.Injective t)
    {A B : Matrix (Fin 4) (Fin 4) ℂ} (htr : A.trace = B.trace)
    (h₁ : ∀ k, measureAt (multiplier4 a (t k)) obs4a A =
      measureAt (multiplier4 a (t k)) obs4a B)
    (h₂ : ∀ k, measureAt (multiplier4 a (t k)) obs4b A =
      measureAt (multiplier4 a (t k)) obs4b B)
    (h₃ : (obs4c * A).trace = (obs4c * B).trace) : A = B := by
  simp only [mean_eq29] at h₁ h₂
  have e := distinct_samples ht (with_constant ha hp) h₁
  have f := distinct_samples ht (with_constant ha hp) h₂
  have da := congrFun e 0
  have db := congrFun f 0
  simp [trace,modes4,obs4a,obs4b,Fin.sum_univ_succ] at htr da db
  have d2 : A 0 0 + A 1 1 - 2 * A 2 2 = B 0 0 + B 1 1 - 2 * B 2 2 := by
    apply unscale (n := 3) (by decide)
    linear_combination db
  simp [obs4c,trace,mul_apply,Fin.sum_univ_succ] at h₃
  have d3 : A 0 0 + A 1 1 + A 2 2 - 3 * A 3 3 = B 0 0 + B 1 1 + B 2 2 - 3 * B 3 3 := by
    apply unscale (n := 6) (by decide)
    linear_combination h₃
  have d00 : A 0 0 = B 0 0 := by linear_combination htr / 4 + d3 / 12 + d2 / 6 + da / 2
  have d11 : A 1 1 = B 1 1 := by linear_combination htr / 4 + d3 / 12 + d2 / 6 - da / 2
  have d22 : A 2 2 = B 2 2 := by linear_combination htr / 4 + d3 / 12 - d2 / 3
  have d33 : A 3 3 = B 3 3 := by linear_combination (htr - d3) / 4
  have p01 : A 0 1 = B 0 1 ∧ A 1 0 = B 1 0 := by
    apply pair_eq
    · simpa [modes4,obs4a,edge] using congrFun e 1
    · simpa [modes4,obs4b,edge] using congrFun f 1
  have p02 : A 0 2 = B 0 2 ∧ A 2 0 = B 2 0 := by
    apply pair_eq
    · simpa [modes4,obs4b,edge] using congrFun f 2
    · simpa [modes4,obs4a,edge] using congrFun e 2
  have p03 : A 0 3 = B 0 3 ∧ A 3 0 = B 3 0 := by
    apply pair_eq
    · simpa [modes4,obs4a,edge] using congrFun e 3
    · simpa [modes4,obs4b,edge] using congrFun f 3
  have p12 : A 1 2 = B 1 2 ∧ A 2 1 = B 2 1 := by
    apply pair_eq
    · simpa [modes4,obs4b,edge] using congrFun f 4
    · simpa [modes4,obs4a,edge] using congrFun e 4
  have p13 : A 1 3 = B 1 3 ∧ A 3 1 = B 3 1 := by
    apply pair_eq
    · simpa [modes4,obs4a,edge] using congrFun e 5
    · simpa [modes4,obs4b,edge] using congrFun f 5
  have p23 : A 2 3 = B 2 3 ∧ A 3 2 = B 3 2 := by
    apply pair_eq
    · simpa [modes4,obs4b,edge] using congrFun f 6
    · simpa [modes4,obs4a,edge] using congrFun e 6
  ext i j
  fin_cases i <;> fin_cases j <;> simp [d00, d11, d22, d33, p01, p02, p03, p12, p13, p23]

end QatlibQuantumMeasurement.Papers.DynDecohQST20
