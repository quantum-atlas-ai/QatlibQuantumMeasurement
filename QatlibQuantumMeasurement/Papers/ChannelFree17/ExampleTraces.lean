module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.PauliProtocol
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

/-!
# Equations (14), (16) and (17) on the north pole

The example formulas give inconsistent traces on a unit pure input.
For one receiver, the factor on each matched measurement effect is
the symmetric input dimension times its ensemble weight.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

public noncomputable def paperExample (m : ℕ) (ρ : Q) : Q :=
  (1/6:ℂ) • ∑ j : Fin 6, (ρ * qubit (sixGuesses j)).trace ^ m • qubit (sixGuesses j)

/-- Normalization checks for the six given states. The weight 1/6 in
the sums in (14) and (16) omits the factor two or three respectively. -/
public theorem unnormalized_examples :
    let ρ := qubit ![0,0,1]
    ρ = !![1,0;0,0] ∧
    (paperExample 1 ρ).trace = 1/2 ∧
    (paperExample 2 ρ).trace = 1/3 ∧
    ((1/2:ℂ) • ρ + (1/2:ℂ) • (1:Q)).trace = 3/2 := by
  intro ρ
  have hz : ρ = !![1,0;0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [ρ, qubit, RehacekMin04.rho, RehacekMin04.blochOp, RehacekMin04.pauliZ]
  refine ⟨hz, ?_⟩
  rw [hz]
  norm_num [paperExample, trace_smul, Matrix.trace_sum, Matrix.trace_add, trace_one,
    smul_eq_mul, qubit, RehacekMin04.rho_trace, Fin.sum_univ_six, sixGuesses,
    RehacekMin04.rho, RehacekMin04.blochOp, RehacekMin04.pauliX, RehacekMin04.pauliY,
    RehacekMin04.pauliZ, trace_fin_two, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]

end QatlibQuantumMeasurement.Papers.ChannelFree17
