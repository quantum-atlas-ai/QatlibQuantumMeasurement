module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.TableData
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Table II, final line

The global y half-turn flips X but preserves Y. In particular a down
edge paired with the +Y state of the second spin has signed readouts
5 and 11 equal to zero and one.
-/

open Matrix Complex
open scoped ComplexOrder Kronecker

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

local notation "T" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

private def downY (i : Fin 2 × Fin 2) : ℂ :=
  if i.1 = 0 then 0 else if i.2 = 0 then 1 else I

set_option maxHeartbeats 640000 in
/-- A physical product state gives the wrong Y expectation under the
printed subtraction and an incorrect corner entry of the density matrix. -/
public theorem table_sign_counterexample :
    ∃ ρ : T, ρ.PosSemidef ∧ ρ.trace = 1 ∧ tableI ρ 5 = 0 ∧ tableI ρ 11 = 1 ∧
      pairRead ρ 1 edgeY = 1 ∧ ρ (0,0) (1,1) = 0 ∧
      tableII (tableI ρ) (0,0) (1,1) = (-1+I)/2 := by
  let ρ : T := (1/2:ℝ) • vecMulVec downY (star downY)
  refine ⟨ρ, (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  norm_num [tableII, tableIIWith, tableI, pairRead, Matrix.trace, Fintype.sum_prod_type,
    Fin.sum_univ_two, Matrix.mul_apply, edgeUp, edgeDown, edgeX, edgeY, Matrix.one_apply,
    ρ, vecMulVec, downY, Complex.real_smul, I_mul_I]
  ring_nf
  all_goals norm_num [I_sq]

end QatlibQuantumMeasurement.Papers.EdgeBlock08
