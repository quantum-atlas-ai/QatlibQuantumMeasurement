module

public import QatlibQuantumMeasurement.Papers.GHZUnique25.GHZMarginals
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The spectrum of the common even-weight marginal

Reordering as 00, 11, 01, 10 gives the two blocks of (B12) and
(B13). We compute the determinant directly, avoiding the sign error
in the intermediate line (B15).
-/

open Matrix
namespace QatlibQuantumMeasurement.Papers.GHZUnique25
noncomputable section

private def e : Fin 2 ⊕ Fin 2 ≃ Bool × Bool where
  toFun
    | .inl i => if i=0 then (false,false) else (true,true)
    | .inr i => if i=0 then (false,true) else (true,false)
  invFun
    | (false,false) => .inl 0
    | (true,true) => .inl 1
    | (false,true) => .inr 0
    | (true,false) => .inr 1
  left_inv x := by rcases x with i|i <;> fin_cases i <;> rfl
  right_inv x := by rcases x with ⟨a,b⟩;cases a <;> cases b <;> rfl

private def coeffs (a b c : ℝ) : Fin 5 → ℂ := ![↑a,0,↑b,0,↑c]

private def outer (a b c : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(a:ℂ)^2+(b:ℂ)^2/6-z,↑(Real.sqrt 6)⁻¹*b*(a+c);
    ↑(Real.sqrt 6)⁻¹*b*(a+c),(c:ℂ)^2+(b:ℂ)^2/6-z]

private def middle (b : ℝ) (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(b:ℂ)^2/3-z,(b:ℂ)^2/3;(b:ℂ)^2/3,(b:ℂ)^2/3-z]

set_option maxHeartbeats 500000 in
private lemma blocks (a b c : ℝ) (z : ℂ) :
    (symTwoRDM (coeffs a b c) - z • 1).submatrix e e =
    fromBlocks (outer a b c z) 0 0 (middle b z) := by
  ext i j
  rcases i with i|i <;> rcases j with j|j <;> fin_cases i <;> fin_cases j <;>
    norm_num [e,symTwoRDM,coeffs,outer,middle,Complex.normSq_ofReal,Matrix.one_apply,
      Matrix.submatrix_apply] <;> ring

/-- The characteristic equation of the actual two-body marginal,
with all four roots of (B14), (B17), counted with multiplicity. -/
public theorem even_spectrum (a b c : ℝ) (i j : Fin 4) (h : i≠j) (z : ℂ) :
    let t := a^2+c^2+b^2/3
    let s := Real.sqrt ((a+c)^2*((a-c)^2+2*b^2/3))
    (twoRDM i j (symState ![↑a,0,↑b,0,↑c]) - z • 1).det =
    z * (z-2*(b:ℂ)^2/3) * (z-↑((t+s)/2)) * (z-↑((t-s)/2)) := by
  intro t s
  change (twoRDM i j (symState (coeffs a b c)) - z • 1).det = _
  rw [twoRDM_symState_eq _ h,← det_submatrix_equiv_self e,blocks,det_fromBlocks_zero₁₂,
    det_fin_two,det_fin_two]
  have hs : (s:ℂ)^2 = ((a:ℂ)+c)^2*((a-c:ℂ)^2+2*b^2/3) := by
    exact_mod_cast Real.sq_sqrt (by positivity : 0≤(a+c)^2*((a-c)^2+2*b^2/3))
  have hr : ((Real.sqrt 6:ℝ):ℂ)⁻¹^2 = 1/6 := by
    rw [inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  simp only [outer,middle,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one,t]
  push_cast
  have hc : ((Real.sqrt 6:ℝ):ℂ)⁻¹ * b * (a+c) * (((Real.sqrt 6:ℝ):ℂ)⁻¹*b*(a+c)) =
      (b:ℂ)^2 * (a+c)^2/6 := by
    linear_combination (↑b:ℂ)^2 * ((a:ℂ)+c)^2 * hr
  rw [hc]
  linear_combination z*(z-2*(b:ℂ)^2/3)/4 * hs

end
end QatlibQuantumMeasurement.Papers.GHZUnique25
