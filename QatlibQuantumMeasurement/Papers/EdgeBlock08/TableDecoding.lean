module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.TableData
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

local notation "T" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

set_option maxHeartbeats 1800000 in
/-- With the corrected sign, Table II reconstructs all sixteen entries from the signed expectations
of Table I. The identity also holds without Hermiticity. -/
public theorem table_reconstruction_corrected (ρ : T) : correctedTable (tableI ρ) = ρ := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l
  all_goals
    simp [correctedTable, tableIIWith, tableI]
  all_goals
    simp [pairRead, Matrix.trace, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.mul_apply, edgeUp, edgeDown, edgeX, edgeY, Matrix.one_apply]
  all_goals ring_nf
  all_goals simp [I_sq]
  all_goals ring

end QatlibQuantumMeasurement.Papers.EdgeBlock08
