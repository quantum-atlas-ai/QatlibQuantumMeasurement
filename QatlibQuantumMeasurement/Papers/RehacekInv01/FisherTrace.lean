module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.FieldSimp
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
public import Mathlib.Topology.Algebra.Monoid

/-! ## The inverse trace in equations (17)–(20)

A contains the centered measurement rows in orthonormal coordinates.
The two-sided Gram assumptions express completeness and the block
projector obtained from the MUB overlaps. For (17) the weights are
p(1−p)/N. For categorical Fisher information they are p/N.
-/

@[expose] public section
open Matrix
namespace QatlibQuantumMeasurement.Papers.RehacekInv01
noncomputable section

variable {B J K : Type*} [Fintype B] [Fintype J] [Fintype K]
  [DecidableEq B] [DecidableEq J] [DecidableEq K]

def centeredCov (w : B × J → ℝ) : Matrix (B × J) (B × J) ℝ :=
  of fun i j => (if i=j then w i else 0) -
    if i.1=j.1 then w i*w j/(∑ k, w (i.1,k)) else 0

def info (A : Matrix (B × J) K ℝ) (w : B × J → ℝ) : Matrix K K ℝ :=
  Aᵀ * diagonal (fun i => (w i)⁻¹) * A

omit [Fintype B] [Fintype K] [DecidableEq K] in
private theorem rows_zero (w : B × J → ℝ) (ht : ∀ b, (∑ k, w (b,k)) ≠ 0) (i : B × J) (b : B) :
    ∑ j, centeredCov w i (b,j) = 0 := by
  obtain ⟨a,k⟩ := i
  by_cases he : a=b
  · subst b
    simp [centeredCov,Finset.sum_sub_distrib,← Finset.sum_div,← Finset.mul_sum,ht]
  simp [centeredCov,he]

omit [DecidableEq K] in
private theorem left_center (w : B × J → ℝ) (ht : ∀ b, (∑ k, w (b,k)) ≠ 0)
    (A : Matrix (B × J) K ℝ)
    (h : ∀ i j, (A * Aᵀ) i j = (if i=j then 1 else 0) -
      if i.1 = j.1 then (Fintype.card J : ℝ)⁻¹ else 0) :
    centeredCov w * (A * Aᵀ) = centeredCov w := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [h, mul_sub, Finset.sum_sub_distrib, mul_ite, mul_zero, mul_one,
    Finset.sum_ite_eq', Finset.mem_univ,ite_true]
  rw [Fintype.sum_prod_type,Finset.sum_comm]
  simp [← Finset.sum_mul,rows_zero w ht]

omit [Fintype K] [DecidableEq K] in
private theorem remove_weights (w : B × J → ℝ) (hw : ∀ i, w i ≠ 0)
    (A : Matrix (B × J) K ℝ) (h : ∀ b k, ∑ j, A (b,j) k = 0) :
    centeredCov w * (diagonal (fun i => (w i)⁻¹) * A) = A := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [diagonal_mul, centeredCov, of_apply, sub_mul, Finset.sum_sub_distrib,
    ite_mul, zero_mul,Finset.sum_ite_eq, Finset.mem_univ,ite_true]
  rw [← mul_assoc,mul_inv_cancel₀ (hw _),one_mul,Fintype.sum_prod_type]
  have eq (l : J) :
      w i*w (i.1,l)/(∑ k, w (i.1,k)) * ((w (i.1,l))⁻¹ * A (i.1,l) j) =
        (w i/(∑ k, w (i.1,k)))*A (i.1,l) j := by
    rw [div_mul_eq_mul_div,div_mul_eq_mul_div,← mul_assoc, mul_assoc (w i),
      mul_inv_cancel₀ (hw _),mul_one]
  rw [Finset.sum_comm]
  simp [eq,← Finset.mul_sum,h]

/-- Equation (20) as a matrix identity for (17). The proof applies
also to the exact multinomial information with its own weights. -/
theorem fisher_trace (w : B × J → ℝ) (hw : ∀ i, w i ≠ 0)
    (ht : ∀ b, (∑ k, w (b,k)) ≠ 0)
    (A : Matrix (B × J) K ℝ) (ha : Aᵀ * A = 1) (hz : ∀ b k, ∑ j, A (b,j) k = 0)
    (h : ∀ i j, (A * Aᵀ) i j = (if i=j then 1 else 0) -
      if i.1 = j.1 then (Fintype.card J : ℝ)⁻¹ else 0) :
    ((info A w)⁻¹).trace = ∑ b, ((∑ j, w (b,j)) -
      (∑ j, (w (b,j))^2)/(∑ j, w (b,j))) := by
  have hc := left_center w ht A h
  have he : (info A w)⁻¹ = Aᵀ * centeredCov w * A := by
    apply inv_eq_left_inv
    simp only [info,Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A Aᵀ,← Matrix.mul_assoc (centeredCov w), hc, remove_weights w hw A hz,ha]
  rw [he,Matrix.mul_assoc,trace_mul_comm,Matrix.mul_assoc,hc]
  simp [Matrix.trace,Fintype.sum_prod_type,centeredCov,Finset.sum_sub_distrib,Finset.sum_div,sq]

omit [Fintype K] [DecidableEq K] in
/-- For complete categorical measurements the Fisher contribution is
N times the one-trial expected score product. -/
theorem categorical_info (p : B × J → ℝ) (hp : ∀ i, p i ≠ 0)
    (N : ℝ) (hn : N ≠ 0) (A : Matrix (B × J) K ℝ) (k l : K) :
    info A (fun i => p i / N) k l =
      N * ∑ i, p i * (A i k / p i) * (A i l / p i) := by
  rw [info,mul_apply,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_diagonal,transpose_apply]
  field_simp [hp]

/-- With the actual multinomial weights, the asymptotically efficient
inverse trace equals the direct inversion risk (10). -/
theorem multinomial_trace (p : B × J → ℝ) (hp : ∀ i, p i ≠ 0)
    (hnorm : ∀ b, ∑ j, p (b,j) = 1) (N : ℝ) (hn : N ≠ 0)
    (A : Matrix (B × J) K ℝ) (ha : Aᵀ * A = 1) (hz : ∀ b k, ∑ j, A (b,j) k = 0)
    (h : ∀ i j, (A * Aᵀ) i j = (if i=j then 1 else 0) -
      if i.1 = j.1 then (Fintype.card J : ℝ)⁻¹ else 0) :
    ((info A (fun i => p i / N))⁻¹).trace = (∑ i, p i*(1-p i))/N := by
  have htot (b : B) : (∑ k, p (b,k)/N) = 1/N := by rw [← Finset.sum_div, hnorm]
  rw [fisher_trace _ (fun i => div_ne_zero (hp i) hn) (fun b => by
    rw [htot];exact div_ne_zero one_ne_zero hn) A ha hz h, Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [htot]
  simp only [div_pow, ← Finset.sum_div, mul_sub, mul_one, ← sq, Finset.sum_sub_distrib,hnorm]
  field_simp

/-- At the maximally mixed qutrit, each of the four blocks has three
identical frequencies. The two inverse trace formulas disagree at every
sample size, including in the leading constant. -/
theorem uniform_qutrit (N : ℝ) (hn : N ≠ 0) :
    let exactWeight : ℝ := (1/3)/N
    let approxWeight : ℝ := ((1/3)*(1-1/3))/N
    let scaled (w : ℝ) := N*4*(3*w - 3*w^2/(3*w))
    scaled exactWeight = 8/3 ∧ scaled approxWeight = 16/9 ∧ (16:ℝ)/9 < 8/3 := by
  dsimp
  refine ⟨?_,?_,by norm_num⟩ <;> field_simp <;> ring

/-- For relative likelihood exp(−xᵀFx), a unit log drop along an axis
with eigenvalue four occurs at 1/2. -/
theorem semiaxes :
    (1:ℝ)^2 = 1 ∧ 4 * ((1:ℝ)/2)^2 = 1 ∧ 4 * ((1:ℝ)/4)^2 ≠ 1 ∧
      (1:ℝ) + 1/2 ≠ 1 + 1/4 := by norm_num

/-- A normalized traceless direction in dimension three makes the
candidate effect in (21) exceed one on its first basis state. -/
theorem effect_bound :
    let a := 2 / Real.sqrt 6
    let b := -1 / Real.sqrt 6
    a + b + b = 0 ∧ a^2 + b^2 + b^2 = 1 ∧ 1 < 1/2 + Real.sqrt 2/2 * a := by
  have h : (Real.sqrt 6)^2 = 6 := Real.sq_sqrt (by norm_num)
  have h' : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
  have hp : 0 < Real.sqrt 6 := by positivity
  have hs : 0 < Real.sqrt 2 := by positivity
  dsimp
  refine ⟨by ring, ?_, ?_⟩
  · field_simp
    nlinarith
  · have hlt : Real.sqrt 6 < 2 * Real.sqrt 2 := by nlinarith
    field_simp
    linarith


omit [DecidableEq K] in
/-- Equation (18) in the stated large-sample regime, conditional on
the cited per-coordinate asymptotic efficiency. -/
theorem asymptotic_risk (mse : ℕ → K → ℝ) (A : Matrix K K ℝ)
    (he : ∀ k, Filter.Tendsto (fun n : ℕ => n * mse n k) Filter.atTop (nhds (A k k))) :
    Filter.Tendsto (fun n : ℕ => n * ∑ k, mse n k) Filter.atTop (nhds A.trace) := by
  simp only [Finset.mul_sum,Matrix.trace,diag_apply]
  exact tendsto_finsetSum _ (fun i _ => he i)

omit [DecidableEq K] in
/-- The value of (23)–(24) on the domain where (22) gives probabilities. -/
theorem orthogonal_risk (a : K → ℝ) (d pur : ℝ) (h : (∑ j, (a j)^2) = pur - 1/d) :
    let p := fun j => 1/2 + Real.sqrt 2/2*a j
    2*(∑ j, p j*(1-p j)) = (Fintype.card K:ℝ)/2 + 1/d - pur := by
  intro p
  have e (i) : 2*(p i*(1-p i)) = 1/2 - (a i)^2 := by
    unfold p
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    linear_combination -(a i)^2/2*hs
  rw [Finset.mul_sum]
  simp only [e, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,nsmul_eq_mul,h]
  ring

end
end QatlibQuantumMeasurement.Papers.RehacekInv01
