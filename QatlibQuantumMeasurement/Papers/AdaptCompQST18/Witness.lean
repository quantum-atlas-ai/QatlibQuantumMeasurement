module

public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two obstructions to adaptive certification

For computational-basis data (1/2,1/2), the two X states have a common
eigenbasis. After adding X data (1/2,1/2), a full-rank linear witness can
have constant expectation on a set that still contains both Y states.
-/

open Matrix
open scoped ComplexOrder ComplexConjugate MatrixOrder

namespace QatlibQuantumMeasurement.Papers.AdaptCompQST18

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

/-- Equatorial pure states for phases of modulus one. -/
public noncomputable def equator (z : ℂ) : Q :=
  !![1/2, z/2; conj z/2, 1/2]

/-- The data set of the first, computational-basis measurement. -/
public def balancedData (ρ : Q) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ 0 0 = 1/2 ∧ ρ 1 1 = 1/2

private lemma state {z : ℂ} (hz : z * conj z = 1) : balancedData (equator z) := by
  let v : Fin 2 → ℂ := ![z,1]
  have h : equator z = (1/2 : ℝ) • vecMulVec v (star v) := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [equator, v, vecMulVec, Complex.real_smul]
    all_goals first | exact hz | ring
  refine ⟨h.symm ▸ ?_, ?_, rfl, rfl⟩
  · exact (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · norm_num [equator, Matrix.trace, Fin.sum_univ_two]

private lemma xdata :
    balancedData (equator 1) ∧ balancedData (equator (-1)) ∧
    equator 1 + equator (-1) = 1 ∧ equator 1 * equator (-1) = 0 ∧
    equator 1 * equator 1 = equator 1 ∧ equator (-1) * equator (-1) = equator (-1) := by
  refine ⟨state (by simp), state (by simp), ?_, ?_, ?_, ?_⟩
  all_goals ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [equator, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

/-- Appendix C. Opposite X projectors have exactly the same computational
probabilities and the same two eigenprojectors. The overlap entry retained
in (C2) is 1/2 and is invertible even though the eigenvalue lists differ. -/
public theorem erratum_e003_common_eigenbasis :
    let P := equator 1
    let R := equator (-1)
    balancedData P ∧ balancedData R ∧ P + R = 1 ∧ P * R = 0 ∧ P * P = P ∧ R * R = R ∧
      P ≠ R ∧ IsUnit (P 1 1) ∧ P 1 1 - R 1 1 = 0 := by
  obtain ⟨hp, hr, hs, ho, hi, hj⟩ := xdata
  refine ⟨hp, hr, hs, ho, hi, hj, ?_, ?_, ?_⟩
  · intro he
    have hc := congrArg (fun M : Q => M 0 1) he
    norm_num [equator] at hc
  · norm_num [equator, isUnit_iff_ne_zero]
  · simp [equator]

/-- Appendix B. The initial width is strictly positive, as witnessed by
P and R. At the second step every compatible state gives the same witness
value. The two distinct Y states are both compatible. -/
public theorem erratum_e002_zero_width :
    let P := equator 1
    let R := equator (-1)
    let Z := (1/4 : ℝ) • (1 : Q) + (1/2 : ℝ) • P
    let C := fun ρ => balancedData ρ ∧ (ρ * P).trace = 1/2
    balancedData P ∧ balancedData R ∧ P + R = 1 ∧ P * R = 0 ∧
    Z.PosSemidef ∧ Z.trace = 1 ∧ IsUnit Z.det ∧
    (P * Z).trace = 3/4 ∧ (R * Z).trace = 1/4 ∧
    (∀ ρ, C ρ → (ρ * Z).trace = 1/2) ∧
    C (equator Complex.I) ∧ C (equator (-Complex.I)) ∧
      equator Complex.I ≠ equator (-Complex.I) := by
  intro P R Z C
  obtain ⟨hp, hr, hs, ho, hi, _⟩ := xdata
  refine ⟨hp, hr, hs, ho, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact (PosSemidef.one.smul (by norm_num : (0 : ℝ) ≤ 1/4)).add
      (hp.1.smul (by norm_num : (0 : ℝ) ≤ 1/2))
  · norm_num [Z, trace_add, trace_smul, P, hp.2.1, Complex.real_smul]
  · norm_num [Z, P, equator, isUnit_iff_ne_zero, Matrix.det_fin_two, Complex.real_smul]
  · unfold Z P
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, hi, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hp.2.1]
    norm_num [Complex.real_smul]
  · unfold Z P R
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hr.2.1, Matrix.trace_mul_comm, ho]
    norm_num [Complex.real_smul]
  · rintro ρ ⟨hρ, h⟩
    unfold Z
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, hρ.2.1, h]
    norm_num [Complex.real_smul]
  · refine ⟨state (by simp), ?_⟩
    norm_num [P, equator, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · refine ⟨state (by simp), ?_⟩
    norm_num [P, equator, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · intro he
    have hc := congrArg (fun M : Q => (M 0 1).im) he
    norm_num [equator, Complex.div_ofNat_im] at hc

end QatlibQuantumMeasurement.Papers.AdaptCompQST18
