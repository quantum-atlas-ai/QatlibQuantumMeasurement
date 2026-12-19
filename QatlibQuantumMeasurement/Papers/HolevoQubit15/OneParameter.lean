module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Testing the last equivalence in Theorem II.5

At the origin of the one-parameter line with Bloch vector (t,0,1/2),
the SLD and its dual are both X. Its scalar objective is minimal at X,
yet the commutation operator sends X outside its real span. Eq. (24)
already rules out every candidate in that span when tested against Y.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.HolevoQubit15

noncomputable section
local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

def transverseLine (t : ℝ) : Q := !![3/4, (t:ℂ)/2; (t:ℂ)/2, 1/4]
def transverseSLD : Q := !![0,1;1,0]
def transverseDeriv : Q := (1/2:ℂ) • transverseSLD

/-- The score is the actual parameter derivative. Every state in this
open interval is strictly positive and trace one. -/
theorem transverse_regular (t : ℝ) (ht : |t| < 1/2) :
    (transverseLine t).PosDef ∧ (transverseLine t).trace = 1 ∧
    ∀ i j, HasDerivAt (fun s : ℝ => transverseLine s i j) (transverseDeriv i j) t := by
  have h : 0 < 3/4-t^2 := by nlinarith [sq_abs t, abs_nonneg t]
  let a : Fin 2 → ℂ := ![2*(t:ℂ),1]
  let b : Fin 2 → ℂ := ![1,0]
  have hp : (transverseLine t).PosSemidef := by
    have he : transverseLine t = (1/4:ℝ) • vecMulVec a (star a) +
        (3/4-t^2) • vecMulVec b (star b) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        norm_num [transverseLine, a, b, vecMulVec, Complex.real_smul,
          show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]] <;> ring
    rw [he]
    exact ((posSemidef_vecMulVec_self_star a).smul (by norm_num : (0:ℝ) ≤ 1/4)).add
      ((posSemidef_vecMulVec_self_star b).smul h.le)
  refine ⟨hp.posDef_iff_det_ne_zero.mpr ?_, by norm_num [transverseLine], ?_⟩
  · intro hz
    have he := congrArg Complex.re hz
    norm_num [transverseLine, det_fin_two, Complex.mul_re] at he
    nlinarith
  · intro i j
    fin_cases i <;> fin_cases j
    all_goals norm_num [transverseLine, transverseDeriv, transverseSLD]
    all_goals try exact hasDerivAt_const _ _
    all_goals
      simpa using! ((Complex.ofRealCLM.hasDerivAt (x := t)).div_const (2:ℂ))

/-- Exact local constraints from the variational bound in the scalar case. -/
def transverseAdmissible (A : Q) : Prop :=
  A.IsHermitian ∧ (transverseLine 0 * A).trace = 0 ∧ (transverseDeriv * A).trace = 1

private theorem score_lower (A : Q) (ha : transverseAdmissible A) :
    1 ≤ (transverseLine 0 * (Aᴴ * A)).trace.re := by
  have hc := congrArg Complex.re ha.2.2
  have hh := congrArg Complex.re (ha.1.apply 0 1)
  norm_num [transverseDeriv, transverseSLD, trace_fin_two, Matrix.mul_apply, vecMul,
    dotProduct, Fin.sum_univ_two, Complex.mul_re] at hc hh
  have h0 : (A 0 1).re = 1 := by linarith
  have h1 : (A 1 0).re = 1 := by linarith
  norm_num [transverseLine, trace_fin_two, Matrix.mul_apply, vecMul, dotProduct,
    Fin.sum_univ_two, Complex.mul_re, h0, h1]
  nlinarith [sq_nonneg (A 0 0).re, sq_nonneg (A 0 0).im,
    sq_nonneg (A 1 1).re, sq_nonneg (A 1 1).im, sq_nonneg (A 1 0).im,
    sq_nonneg (A 0 1).im]

/-- Z at the dual SLD gives the minimum for every positive weight,
while Eq. (24) fails for every real multiple of the SLD. -/
theorem all_weights_without_invariance :
    let ρ := transverseLine 0
    let X := transverseSLD
    let Y : Q := !![0,-I;I,0]
    ρ * X + X * ρ = (2:ℂ) • transverseDeriv ∧ transverseAdmissible X ∧
    (ρ * (Xᴴ * X)).trace = 1 ∧
    (∀ w : ℝ, 0 < w → IsLeast
      ((fun A => w * (ρ * (Aᴴ * A)).trace.re) '' {A | transverseAdmissible A})
      (w * (ρ * (Xᴴ * X)).trace.re)) ∧
    ∀ a : ℝ, ((ρ * (Yᴴ * (a • X))).trace.re : ℂ) ≠
      (ρ * (Yᴴ * X - X * Yᴴ)).trace / (2*I) := by
  intro ρ X Y
  have hs : ρ * X + X * ρ = (2:ℂ) • transverseDeriv := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ρ, X, transverseLine, transverseSLD, transverseDeriv, Matrix.mul_apply,
        vecMul, dotProduct, Fin.sum_univ_two]
  have hx : transverseAdmissible X := by
    refine ⟨?_,?_,?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [X, transverseSLD]
    all_goals norm_num [X, transverseLine, transverseDeriv, transverseSLD,
      Matrix.mul_apply, vecMul, dotProduct, Fin.sum_univ_two]
  have he : (ρ * (Xᴴ * X)).trace = 1 := by
    simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    norm_num [ρ,X,transverseLine,transverseSLD]
  refine ⟨hs,hx,he,?_,?_⟩
  · intro w hw
    refine ⟨⟨X,hx,rfl⟩,?_⟩
    rintro _ ⟨A,hA,rfl⟩
    rw [he,one_re]
    exact mul_le_mul_of_nonneg_left (score_lower A hA) hw.le
  intro a
  simp only [trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
    Matrix.sub_apply, Matrix.smul_apply]
  norm_num [ρ,X,Y,transverseLine,transverseSLD,Complex.real_smul,Complex.mul_re]
  rw [show (3 / 4 * (-I - I) + 1 / 4 * (I + I)) = -I by ring]
  exact Ne.symm (div_ne_zero (neg_ne_zero.mpr I_ne_zero) (mul_ne_zero two_ne_zero I_ne_zero))

end
end QatlibQuantumMeasurement.Papers.HolevoQubit15
