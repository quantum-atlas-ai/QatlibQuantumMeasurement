module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Risk comparison over the entire rebit disk in Fig. 1

Ferrie and Blume-Kohout, arXiv:1808.01072v1, Eqs. (8)–(11). There are
four independent shots on each axis. Summing the 25 count pairs leaves
a symmetric polynomial in the two squared Bloch coordinates. We use
exact rational bounds for its radical coefficients.
-/

open Finset

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

@[expose] public section

/-- Binomial probability for four Pauli measurements with mean x. -/
noncomputable def fourCounts (x : ℝ) (i : Fin 5) : ℝ :=
  (Nat.choose 4 i : ℝ) * ((1 + x) / 2) ^ i.val * ((1 - x) / 2) ^ (4 - i.val)

/-- One coordinate of the inversion estimate in Eq. (8). -/
noncomputable def rawCoord (i : Fin 5) : ℝ := (2 * (i.val : ℝ) - 4) / 4

/-- Squared Hilbert–Schmidt loss in rebit coordinates. The radius used
outside the open disk is one in (9) and √(1−h) in (10). -/
noncomputable def clippedLoss (x z radius a b : ℝ) : ℝ :=
  let t := if a^2 + b^2 < 1 then 1 else radius / Real.sqrt (a^2 + b^2)
  ((x - t*a)^2 + (z - t*b)^2) / 2

/-- Expected squared Hilbert–Schmidt loss of the two-axis estimator. -/
noncomputable def rebitRisk (x z radius : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, fourCounts x i * fourCounts z j *
    clippedLoss x z radius (rawCoord i) (rawCoord j)

private noncomputable def slope (q : ℝ) : ℝ :=
  if q = 1 then 1 else if q = 2 then Real.sqrt 2 / 2 else 2 * Real.sqrt 5 / 5

private lemma slope_eq (i j : Fin 5) (h : ¬ rawCoord i ^ 2 + rawCoord j ^ 2 < 1) :
    slope (rawCoord i ^ 2 + rawCoord j ^ 2) = (Real.sqrt (rawCoord i ^ 2 + rawCoord j ^ 2))⁻¹ := by
  have ht : rawCoord i ^ 2 + rawCoord j ^ 2 = 1 ∨ rawCoord i ^ 2 + rawCoord j ^ 2 = 2 ∨
      rawCoord i ^ 2 + rawCoord j ^ 2 = 5 / 4 := by
    fin_cases i <;> fin_cases j <;> norm_num [rawCoord] at h <;> norm_num [rawCoord]
  rcases ht with h1 | h2 | h5
  · rw [h1]; norm_num [slope]
  · rw [h2]
    norm_num [slope]
    field_simp
    norm_num
  · have h4 : Real.sqrt 4 = 2 := by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num
    rw [h5]
    norm_num [slope, h4]
    field_simp
    norm_num

private noncomputable def gate (x z r a b : ℝ) : ℝ :=
  if a^2 + b^2 < 1 then 0 else 1 + r - 2 * (x * a + z * b) * slope (a^2+b^2)

private lemma gap (x z r : ℝ) (i j : Fin 5) :
    clippedLoss x z 1 (rawCoord i) (rawCoord j) - clippedLoss x z r (rawCoord i) (rawCoord j) =
      (1 - r) / 2 * gate x z r (rawCoord i) (rawCoord j) := by
  unfold clippedLoss gate
  split
  · ring
  · rename_i h
    rw [slope_eq i j h]
    have hpos : 0 < rawCoord i ^ 2 + rawCoord j ^ 2 := by linarith
    have hs := Real.sq_sqrt hpos.le
    field_simp
    linear_combination (r^2 - 1) * hs

private noncomputable def total (x z r : ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, fourCounts x i * fourCounts z j *
    gate x z r (rawCoord i) (rawCoord j)

private lemma risk_gap (x z r : ℝ) :
    rebitRisk x z 1 - rebitRisk x z r = (1 - r) / 2 * total x z r := by
  unfold rebitRisk total
  simp_rw [← sum_sub_distrib, mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← mul_sub, gap]
  ring

private noncomputable def polynomial (s p a b r : ℝ) : ℝ :=
  (-49/64 - a/8 - r/64 + b/2) * p^2 +
  (-7*a/16 - 3*r/32 + 9/32 + 9*b/20) * p*s +
  (-5*a/8 - 25*r/32 - 3*b/10 + 47/32) * p +
  (-3*b/20 - 17/64 - a/16 + 7*r/64) * s^2 +
  (-b/4 - a/16 + 9/32 + 21*r/32) * s +
  15*r/64 + 15/64

set_option maxHeartbeats 3500000 in
private lemma total_eq (x z r : ℝ) :
    total x z r = polynomial (x^2 + z^2) (x^2 * z^2) (Real.sqrt 2) (Real.sqrt 5) r := by
  norm_num [total, Fin.sum_univ_succ, rawCoord, gate, slope, fourCounts, Nat.choose, polynomial]
  ring

private lemma polynomial_pos {s p a b r : ℝ} (hs : 0 ≤ s) (hs' : s ≤ 1)
    (hp : 0 ≤ p) (hp' : p ≤ 1/4) (ha : a ≤ 1415/1000)
    (hb : 2236/1000 ≤ b) (hb' : b ≤ 2237/1000)
    (hr : 901/1000 ≤ r) (hr' : r ≤ 902/1000) :
    0 < polynomial s p a b r := by
  have h₁ : 0 ≤ (-49/64 - a/8 - r/64 + b/2) * p^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have h₂ : 58/100 * p*s ≤ (-7*a/16 - 3*r/32 + 9/32 + 9*b/20) * p*s :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) hp) hs
  have h₃ : -80/100 * p ≤ (-5*a/8 - 25*r/32 - 3*b/10 + 47/32) * p :=
    mul_le_mul_of_nonneg_right (by linarith) hp
  have h₄ : -60/100 * s^2 ≤ (-3*b/20 - 17/64 - a/16 + 7*r/64) * s^2 :=
    mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h₅ : 22/100 * s ≤ (-b/4 - a/16 + 9/32 + 21*r/32) * s :=
    mul_le_mul_of_nonneg_right (by linarith) hs
  have h₆ := mul_nonneg (show 0 ≤ 80/100 - 58/100 * s by linarith) (sub_nonneg.mpr hp')
  have h₇ := mul_nonneg hs (sub_nonneg.mpr hs')
  unfold polynomial
  linarith

/-- Fig. 1 and Eqs. (8)–(11). With N=4 on each of X and Z, the hedged
estimator has strictly smaller Hilbert–Schmidt risk at every rebit, including
the pure-state circle. This does not extrapolate the plots in Figs. 2–3. -/
theorem hedged_rebit_four_shot_dominance (x z : ℝ) (h : x^2 + z^2 ≤ 1) :
    let N : ℝ := 4
    let hedge := 1/N - 1/N^2
    rebitRisk x z (Real.sqrt (1 - hedge)) < rebitRisk x z 1 := by
  intro N hedge
  let r := Real.sqrt (1 - hedge)
  have hr2 : r ^ 2 = 13/16 := by
    unfold r hedge N
    rw [Real.sq_sqrt] <;> norm_num
  have hr : 901/1000 ≤ r ∧ r ≤ 902/1000 := by
    have hp : 0 ≤ r := Real.sqrt_nonneg _
    constructor <;> nlinarith
  have ha : Real.sqrt 2 ≤ 1415/1000 := by nlinarith [Real.sq_sqrt (show 0 ≤ (2:ℝ) by norm_num)]
  have hb : 2236/1000 ≤ Real.sqrt 5 ∧ Real.sqrt 5 ≤ 2237/1000 := by
    constructor <;> nlinarith [Real.sq_sqrt (show 0 ≤ (5:ℝ) by norm_num), Real.sqrt_nonneg 5]
  have hp : x^2 * z^2 ≤ 1/4 := by
    have ht := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 1 + (x^2 + z^2) by positivity)
    nlinarith [sq_nonneg (x^2 - z^2)]
  change rebitRisk x z r < _
  rw [← sub_pos, risk_gap, total_eq]
  exact mul_pos (by linarith [hr.2])
    (polynomial_pos (by positivity) h (by positivity) hp ha hb.1 hb.2 hr.1 hr.2)

end

end QatlibQuantumMeasurement.Papers.FerrieMLE18
