module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Entry selection from calibration data, Eqs. (4) and (B1)

A pair term uses one four-outcome channel and one single-site channel on each
remaining site. No single-site factor on the chosen pair is counted twice.
The source averages over all distinct unordered pairs.
-/

open Matrix Finset QatlibQuantumMeasurement.Concepts.AssignmentMatrix

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ScalReadout21

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The marginal of the independent assignment column at site i is its
calibrated binary column. Thus the same local matrices in Eq. (4) work for
all 2^n preparations. -/
theorem local_column_eq4 (A : ι → Matrix Bool Bool ℝ)
    (ha : ∀ i, A i ∈ colStochastic ℝ Bool) (y : ι → Bool) (i : ι) (b : Bool) :
    (∑ x : ι → Bool, if x i = b then independent A x y else 0) = A i b (y i) := by
  let f := fun j z => if j = i ∧ z ≠ b then 0 else A j z (y j)
  have h (x : ι → Bool) :
      (if x i = b then independent A x y else 0) = ∏ j, f j (x j) := by
    by_cases he : x i = b
    · rw [ite_eq_left he]
      exact prod_congr rfl fun j _ => by
        by_cases hj : j = i <;> simp [f, hj, he]
    · rw [ite_eq_right he]
      exact (prod_eq_zero (mem_univ i) (by simp [f, he])).symm
  simp_rw [h]
  rw [← Fintype.prod_sum f, prod_eq_single i]
  · cases b <;> simp [f]
  · intro j _ hji
    simp only [f, hji, false_and, ite_false]
    exact sum_col_of_mem_colStochastic (ha j) (y j)
  · simp

/-- In the independent model, at most two basis settings per site suffice.
Use any setting with the requested local input. Its observed marginal is
independent of the remaining input bits. The resulting table recovers every
entry of the full channel, which has one column per input string. -/
theorem calibration_settings_eq4 (A : ι → Matrix Bool Bool ℝ)
    (ha : ∀ i, A i ∈ colStochastic ℝ Bool)
    (probe : ι × Bool → ι → Bool) (hp : ∀ i b, probe (i,b) i = b) :
    let table := fun i => Matrix.of fun a b =>
      ∑ x : ι → Bool, if x i = a then independent A x (probe (i,b)) else 0
    (∀ x y : ι → Bool, independent A x y = ∏ i, table i (x i) (y i)) ∧
      Fintype.card (ι × Bool) = Fintype.card ι * 2 ∧
      Fintype.card (ι → Bool) = 2 ^ Fintype.card ι := by
  intro table
  refine ⟨?_, by simp, by simp⟩
  intro x y
  refine prod_congr rfl fun i _ => ?_
  simp only [table, of_apply, local_column_eq4 A ha, hp]

/-- One summand of (B1). Its local pair indices are ordered as in the two
input and two output bits of the 4 by 4 calibration matrix. -/
noncomputable def pairAssignment (A : ι → Matrix Bool Bool ℝ)
    (C : Matrix (Bool × Bool) (Bool × Bool) ℝ) (i j : ι) :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  Matrix.of fun x y => C (x i, x j) (y i, y j) *
    ∏ k ∈ (univ.erase i).erase j, A k (x k) (y k)

private lemma deleted_product_sum (A : ι → Matrix Bool Bool ℝ)
    (ha : ∀ i, A i ∈ colStochastic ℝ Bool) {i j : ι} (hne : i ≠ j)
    (y : ι → Bool) (z : Bool × Bool) :
    (∑ x : ι → Bool, if (x i, x j) = z then
        ∏ k ∈ (univ.erase i).erase j, A k (x k) (y k) else 0) = 1 := by
  let f := fun k b => if k = i then (if b = z.1 then (1 : ℝ) else 0)
      else if k = j then (if b = z.2 then 1 else 0) else A k b (y k)
  have hs (x : ι → Bool) :
      (if (x i, x j) = z then ∏ k ∈ (univ.erase i).erase j, A k (x k) (y k) else 0) =
        ∏ k, f k (x k) := by
    rw [← prod_erase_mul _ (fun k => f k (x k)) (mem_univ i),
      ← prod_erase_mul _ (fun k => f k (x k)) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
    have hp : (∏ k ∈ (univ.erase i).erase j, f k (x k)) =
        ∏ k ∈ (univ.erase i).erase j, A k (x k) (y k) := by
      apply prod_congr rfl
      intro k hk
      obtain ⟨hkj, hi⟩ := mem_erase.mp hk
      simp [f, hkj, (mem_erase.mp hi).1]
    rw [hp]
    by_cases hi : x i = z.1 <;> by_cases hj : x j = z.2 <;>
      simp [f, hne.symm, hi, hj, Prod.ext_iff]
  simp_rw [hs]
  rw [← Fintype.prod_sum f]
  refine prod_eq_one fun k _ => ?_
  by_cases hi : k = i
  · simp only [f, hi, ite_true, sum_ite_eq', mem_univ]
  by_cases hj : k = j
  · simp only [f, hj, hne.symm, ite_false, ite_true, sum_ite_eq', mem_univ]
  · simp only [f, hi, hj, ite_false]
    exact sum_col_of_mem_colStochastic (ha k) (y k)

/-- The pair mixture (B1) is a stochastic assignment matrix. This also
covers any nonempty subcollection of pairs, provided each has distinct sites. -/
theorem pair_mixture_eqB1 (A : ι → Matrix Bool Bool ℝ)
    (ha : ∀ i, A i ∈ colStochastic ℝ Bool)
    (C : (ι × ι) → Matrix (Bool × Bool) (Bool × Bool) ℝ)
    (pairs : Finset (ι × ι)) (hp : pairs.Nonempty)
    (hc : ∀ e ∈ pairs, C e ∈ colStochastic ℝ (Bool × Bool))
    (hd : ∀ e ∈ pairs, e.1 ≠ e.2) :
    ((pairs.card : ℝ)⁻¹ • ∑ e ∈ pairs, pairAssignment A (C e) e.1 e.2) ∈
      colStochastic ℝ (ι → Bool) := by
  have hcard : (0 : ℝ) < pairs.card := Nat.cast_pos.mpr (card_pos.mpr hp)
  rw [mem_colStochastic_iff_sum]
  constructor
  · intro x y
    rw [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    refine mul_nonneg (inv_pos.mpr hcard).le (sum_nonneg fun e he => ?_)
    exact mul_nonneg (nonneg_of_mem_colStochastic (hc e he))
      (prod_nonneg fun k _ => nonneg_of_mem_colStochastic (ha k))
  · intro y
    have hterm (e : ι × ι) (he : e ∈ pairs) :
        ∑ x, pairAssignment A (C e) e.1 e.2 x y = 1 := by
      calc
        _ = ∑ z : Bool × Bool, C e z (y e.1, y e.2) *
              ∑ x : ι → Bool, if (x e.1, x e.2) = z then
                ∏ k ∈ (univ.erase e.1).erase e.2, A k (x k) (y k) else 0 := by
            simp_rw [mul_sum]
            rw [sum_comm (s := (univ : Finset (Bool × Bool)))]
            simp [pairAssignment, mul_ite]
        _ = _ := by
            simp_rw [deleted_product_sum A ha (hd e he) y, mul_one]
            exact sum_col_of_mem_colStochastic (hc e he) _
    simp only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [sum_comm, sum_congr rfl hterm, sum_const, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hcard.ne']

/-- If the pair calibration itself factors, the corresponding (B1) term
coincides with Eq. (4) for every entry, including zero entries. -/
theorem uncorrelated_pair_eq4 (A : ι → Matrix Bool Bool ℝ)
    (C : Matrix (Bool × Bool) (Bool × Bool) ℝ) (i j : ι) (hne : i ≠ j)
    (hc : ∀ a b c d, C (a,b) (c,d) = A i a c * A j b d) :
    pairAssignment A C i j = independent A := by
  ext x y
  simp only [pairAssignment, independent, of_apply, hc]
  rw [← prod_erase_mul univ (fun k => A k (x k) (y k)) (mem_univ i),
    ← prod_erase_mul _ (fun k => A k (x k) (y k)) (mem_erase.mpr ⟨hne.symm, mem_univ _⟩)]
  ring

end QatlibQuantumMeasurement.Papers.ScalReadout21
