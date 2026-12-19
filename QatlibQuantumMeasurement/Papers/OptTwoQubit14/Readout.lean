module

public import QatlibQuantumMeasurement.Papers.OptTwoQubit14.ConditionNumbers
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases

/-!
# Optimal two-qubit readout

The Euclidean norm here belongs to the sixteen real coordinates of
Eq. (22). The off-diagonal pairs are counted once in this norm.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.OptTwoQubit14

noncomputable section
local notation "T" => Matrix (Fin 4) (Fin 4) ℂ
local notation "V" => EuclideanSpace ℝ (Fin 16)

/-- The packing in Eq. (22). -/
@[expose] public def packed (x : V) : T := !![
  ↑(x 0),x 1+x 2*I,x 3+x 4*I,x 5+x 6*I;
  x 1-x 2*I,↑(x 7),x 8+x 9*I,x 10+x 11*I;
  x 3-x 4*I,x 8-x 9*I,↑(x 12),x 13+x 14*I;
  x 5-x 6*I,x 10-x 11*I,x 13-x 14*I,↑(x 15)]

/-- The real or imaginary transition operator of (A1). -/
@[expose] public def transition (i j : Fin 4) (z : ℂ) : T :=
  single i j (star z/2) + single j i (z/2)

/-- The sixteen generalized Pauli operators, in the order of Eqs. (20)–(21). -/
@[expose] public def gpo : Fin 16 → T := ![
  single 0 0 1,single 1 1 1,single 2 2 1,single 3 3 1,
  transition 0 1 1,transition 0 1 I,transition 0 2 1,transition 0 2 I,
  transition 2 3 1,transition 2 3 I,transition 1 3 1,transition 1 3 I,
  transition 1 2 1,transition 1 2 I,transition 0 3 1,transition 0 3 I]

/-- Row to column permutation in Eq. (23), numbered from zero. -/
@[expose] public def order : Equiv.Perm (Fin 16) where
  toFun := ![0,7,12,15,1,2,3,4,13,14,10,11,8,9,5,6]
  invFun := ![0,4,5,6,7,14,15,1,12,13,10,11,2,8,9,3]
  left_inv := by intro i;fin_cases i <;> rfl
  right_inv := by intro i;fin_cases i <;> rfl

/-- Every imaginary part has a minus sign. -/
@[expose] public def orientation (i : Fin 16) : ℝ :=
  if i.val ≥ 4 ∧ i.val % 2 = 1 then -1 else 1

/-- The data transform as an isometric real linear equivalence. -/
@[expose] public def data : V ≃ₗᵢ[ℝ] V where
  toFun x := WithLp.toLp 2 (fun i => orientation i * x (order i))
  invFun y := WithLp.toLp 2 (fun i => orientation (order.symm i) * y (order.symm i))
  left_inv x := by
    ext i
    simp only [Equiv.apply_symm_apply,orientation]
    split <;> simp
  right_inv x := by
    ext i
    simp only [Equiv.symm_apply_apply,orientation]
    split <;> simp
  map_add' x y := by ext;simp [mul_add]
  map_smul' r x := by ext;simp [mul_left_comm]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq,EuclideanSpace.norm_eq]
    congr 1
    rw [← Equiv.sum_comp order (fun i => ‖x i‖ ^ 2)]
    refine Finset.sum_congr rfl fun i _ => ?_
    change ‖orientation i * x (order i)‖ ^ 2 = _
    unfold orientation
    split <;> simp

private lemma entry (X : T) (i j : Fin 4) (z : ℂ) :
    (X * transition i j z).trace = X j i * (star z/2) + X i j * (z/2) := by
  simp [transition,mul_add,trace_mul_single,div_eq_mul_inv]

set_option maxHeartbeats 800000 in
/-- Equation (23) follows from the trace measurements, including their signs. -/
public theorem data_trace (x : V) (i : Fin 16) :
    (packed x * gpo i).trace = ↑(data x i) := by
  change (packed x * gpo i).trace = ↑(orientation i * x (order i))
  have hp (k : Fin 16) : order k = ![0,7,12,15,1,2,3,4,13,14,10,11,8,9,5,6] k := rfl
  rw [hp]
  fin_cases i <;> norm_num [gpo,entry,orientation,trace_mul_single] <;> norm_num [packed] <;>
    (try ring_nf) <;> norm_num [Complex.I_sq] <;> rfl

/-- Spectral norm condition number and the resulting exact reconstruction. -/
public theorem actual_condition :
    ‖data.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
    ‖data.symm.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
    condNorm ‖data.toLinearIsometry.toContinuousLinearMap‖
      ‖data.symm.toLinearIsometry.toContinuousLinearMap‖ = 1 ∧
    (∀ x : V, data.symm (WithLp.toLp 2 (fun i => (packed x * gpo i).trace.re)) = x) ∧
    (∀ a b : ℝ, 0<b → b≤a → 1 ≤ kappa a b) := by
  simp only [LinearIsometry.norm_toContinuousLinearMap,condNorm,one_mul,data_trace,
    Complex.ofReal_re,WithLp.toLp_ofLp,LinearIsometryEquiv.symm_apply_apply]
  exact ⟨trivial,trivial,trivial,fun _ => trivial,one_le_kappa⟩

end
end QatlibQuantumMeasurement.Papers.OptTwoQubit14
