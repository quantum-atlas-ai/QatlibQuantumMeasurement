module

public import QatlibQuantumMeasurement.Papers.OptTwoQubit14.Readout
public import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness
public import QatlibQuantumMeasurement.Papers.FastSimple19.MutualReadout
import Mathlib.Tactic.FinCases

/-!
# Sharp squared singular-value bounds for Protocols 2 and 5

Both comparisons use precisely the coordinates of (22). The coefficients
of (A2) are unscaled traces against the tensor Pauli operators.
-/

open Matrix Complex Finset
namespace QatlibQuantumMeasurement.Papers.OptTwoQubit14
noncomputable section
local notation "T" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V" => EuclideanSpace ℝ (Fin 16)

/-- Both bounds on the squared norm ratio are attained. -/
@[expose] public def extrema (q : V → ℝ) (l h : ℝ) : Prop :=
  (∀ x, l * ‖x‖^2 ≤ q x ∧ q x ≤ h * ‖x‖^2) ∧
  (∃ x, 0 < ‖x‖^2 ∧ q x = l * ‖x‖^2) ∧
  (∃ x, 0 < ‖x‖^2 ∧ q x = h * ‖x‖^2)

private def diagSq (x : V) := x 0 ^ 2 + x 7 ^ 2 + x 12 ^ 2 + x 15 ^ 2

private lemma diagonal_le (x : V) : diagSq x ≤ ‖x‖^2 := by
  have h := sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({0,7,12,15} : Finset (Fin 16)))
    (f := fun i => (x i)^2) (fun _ _ _ => sq_nonneg _)
  rw [EuclideanSpace.norm_sq_eq]
  simpa [diagSq,add_assoc,Real.norm_eq_abs] using h

set_option maxHeartbeats 650000 in
private lemma packing (x : V) :
    (∑ i, ∑ j, ‖packed x i j‖^2) = 2*‖x‖^2 - diagSq x := by
  have hu : (univ : Finset (Fin 16)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide
  rw [EuclideanSpace.norm_sq_eq,hu]
  simp [packed,Fin.sum_univ_four,diagSq,← normSq_eq_norm_sq,normSq_apply,Real.norm_eq_abs]
  ring

/-- Squared norm of the sixteen measurements (A2). -/
@[expose] public def pauliEnergy (e : (Fin 2 → Fin 2) ≃ Fin 4) (x : V) :=
  ∑ a : Fin 2 → Fin 4, ‖((packed x).submatrix e e * CSQST10.pauliWMat a).trace‖^2

/-- Protocol 2 has squared condition number 8/4 = 2. -/
public theorem pauli_extrema (e : (Fin 2 → Fin 2) ≃ Fin 4) :
    extrema (pauliEnergy e) 4 8 := by
  have h (x : V) : pauliEnergy e x = 4*(2*‖x‖^2 - diagSq x) := by
    have ht := CSQST10.pauliW_parseval_real ((packed x).submatrix e e)
    simp only [CSQST10.hsInner_eq_trace,Fintype.card_fin,Matrix.submatrix_apply] at ht
    have he (i : Fin 4) := Equiv.sum_comp e (fun j => ‖packed x i j‖^2)
    simp only [he,Equiv.sum_comp e (fun i => ∑ j, ‖packed x i j‖^2),packing] at ht
    norm_num at ht
    exact ht
  unfold extrema
  simp_rw [h]
  refine ⟨fun x => ?_,⟨WithLp.toLp 2 (Pi.single 0 (1:ℝ)),?_⟩,
    ⟨WithLp.toLp 2 (Pi.single 1 (1:ℝ)),?_⟩⟩
  · have hd : 0 ≤ diagSq x := by unfold diagSq;positivity
    constructor <;> linarith [diagonal_le x]
  · norm_num [EuclideanSpace.norm_sq_eq,diagSq,Pi.single_apply]
  · norm_num [EuclideanSpace.norm_sq_eq,diagSq,Pi.single_apply]

local notation "B" => Fin (4+1) → Fin 4 → T

private lemma synthesis {E : B} (he : FastSimple19.Mutual E) (X : T) :
    ∑ a, ∑ i, (X * E a i).trace • E a i = X + X.trace • (1:T) := by
  apply FastSimple19.mutual_complete he (by decide)
  intro b j
  have hr (a : Fin (4+1)) :
      ∑ i, (X*E a i).trace * (E a i*E b j).trace =
        (if b=a then (X*E b j).trace - X.trace/4 else 0) + X.trace/4 := by
    by_cases ha : b=a
    · subst a;simp [(he.basis b).overlap]
    · simp only [ite_eq_right ha,zero_add,he.cross a b (Ne.symm ha)]
      rw [← sum_mul,← trace_sum,← Matrix.mul_sum,(he.basis a).resolution,mul_one]
      norm_num [div_eq_mul_inv]
  simp only [Finset.sum_mul,Matrix.smul_mul,trace_sum,trace_smul,smul_eq_mul,hr,add_mul,
    one_mul,trace_add,(he.basis b).unitTrace,mul_one]
  rw [sum_add_distrib]
  simp
  ring

/-- Squared norm of the twenty Protocol 5 probabilities. -/
@[expose] public def mutualEnergy (E : B) (x : V) :=
  ∑ a, ∑ i, ‖(packed x * E a i).trace‖^2

private lemma mutually_unbiased {E : B} (he : FastSimple19.Mutual E)
    (hh : ∀ a i, (E a i).IsHermitian) (X : T) :
    ∑ a, ∑ i, ‖(X * E a i).trace‖^2 = (∑ i, ∑ j, ‖X i j‖^2) + ‖X.trace‖^2 := by
  have hf : (Xᴴ * X).trace.re = ∑ i, ∑ j, ‖X i j‖^2 := by
    have hr (z : ℂ) : star z * z = ↑(normSq z) := by rw [mul_comm,star_def,mul_conj]
    simp only [Matrix.trace,diag_apply,mul_apply,re_sum,conjTranspose_apply,hr,ofReal_re,
      normSq_eq_norm_sq]
    rw [sum_comm]
  have hg (a : Fin (4+1)) (i : Fin 4) :
      (Xᴴ * E a i).trace = star (X * E a i).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,(hh a i).eq,trace_mul_comm]
  have hz := congrArg (fun Z : T => (Xᴴ * Z).trace.re) (synthesis he X)
  simp only [Finset.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,re_sum,smul_eq_mul,hg,
    mul_add,mul_one,trace_add,add_re,hf,trace_conjTranspose,star_def,mul_conj,ofReal_re,
    normSq_eq_norm_sq] at hz
  exact hz

set_option maxHeartbeats 800000 in
/-- The sharp endpoints for Protocol 5 are 1 and 5. The two test
vectors are a diagonal difference and the identity. -/
public theorem mutual_extrema {E : B} (he : FastSimple19.Mutual E)
    (hh : ∀ a i, (E a i).IsHermitian) :
    extrema (mutualEnergy E) 1 5 := by
  have h (x : V) : mutualEnergy E x = 2*‖x‖^2 - diagSq x +
      (x 0 + x 7 + x 12 + x 15)^2 := by
    rw [mutualEnergy,mutually_unbiased he hh,packing]
    simp [Matrix.trace,Fin.sum_univ_four,packed,← Complex.ofReal_add,Real.norm_eq_abs]
  unfold extrema
  simp_rw [h]
  let a : V := WithLp.toLp 2 ![1,0,0,0,0,0,0,-1,0,0,0,0,0,0,0,0]
  let b : V := WithLp.toLp 2 ![1,0,0,0,0,0,0,1,0,0,0,0,1,0,0,1]
  have hu : (univ : Finset (Fin 16)) = {0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15} := by decide
  refine ⟨fun x => ?_,⟨a,?_⟩,⟨b,?_⟩⟩
  · have ht : (x 0 + x 7 + x 12 + x 15)^2 ≤ 4*diagSq x := by
      unfold diagSq
      nlinarith [sq_nonneg (x 0-x 7),sq_nonneg (x 0-x 12),sq_nonneg (x 0-x 15),
        sq_nonneg (x 7-x 12),sq_nonneg (x 7-x 15),sq_nonneg (x 12-x 15)]
    constructor <;> linarith [diagonal_le x,sq_nonneg (x 0 + x 7 + x 12 + x 15)]
  · norm_num [EuclideanSpace.norm_sq_eq,hu,a,diagSq,Real.norm_eq_abs]
  · norm_num [EuclideanSpace.norm_sq_eq,hu,b,diagSq,Real.norm_eq_abs]

end
end QatlibQuantumMeasurement.Papers.OptTwoQubit14
