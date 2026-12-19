module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.ExchangeWait
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The global rotations in Table I and their two-spin effects

In the Heisenberg picture the first selection sandwiches the remaining
effect between the two up projections. The exchange before this selection
is optional. The second exchange is common to all rows.
-/

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker
open Qatlib.Foundations.MatrixAlgebra.CliffordWalk (rotation rotation_unitary rotation_euler)

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

noncomputable section

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def quarterX : Q := rotation edgeX (Real.pi/4)
def quarterY : Q := rotation edgeY (Real.pi/4)
def halfY : Q := rotation edgeY (Real.pi/2)

def pull {ι : Type} [Fintype ι] (A B : Matrix ι ι ℂ) := Aᴴ * B * A

/-- The global rotations are exact Pauli exponentials. -/
private theorem pulseX :
    quarterXᴴ * quarterX = 1 ∧ pull quarterX edgeZ = edgeY ∧
    pull quarterX edgeUp = (1/2:ℂ) • (1 + edgeY) ∧ pull quarterX (-edgeX) = -edgeX := by
  have hh : edgeXᴴ = edgeX := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeX]
  have hx : edgeX * edgeX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeX, Matrix.mul_apply, Fin.sum_univ_two]
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨(rotation_unitary _ hh _).1, ?_⟩
  rw [quarterX, rotation_euler _ hx, Real.cos_pi_div_four, Real.sin_pi_div_four]
  refine ⟨?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pull, Matrix.mul_apply, Fin.sum_univ_two, edgeX, edgeY, edgeUp,
        edgeDown, edgeZ, Matrix.one_apply, Complex.real_smul, I_mul_I]
  all_goals ring_nf
  all_goals norm_num [hs, I_sq, show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  all_goals ring

private theorem pulseY :
    quarterYᴴ * quarterY = 1 ∧ pull quarterY edgeZ = -edgeX ∧
    pull quarterY edgeUp = (1/2:ℂ) • (1 - edgeX) ∧ pull quarterY edgeY = edgeY ∧
    pull halfY edgeUp = edgeDown ∧ pull halfY (-edgeX) = edgeX ∧ pull halfY edgeY = edgeY := by
  have hh : edgeYᴴ = edgeY := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [edgeY]
  have hy : edgeY * edgeY = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [edgeY, Matrix.mul_apply, Fin.sum_univ_two, I_mul_I]
  have hs : (Real.sqrt 2:ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  refine ⟨(rotation_unitary _ hh _).1, ?_⟩
  rw [quarterY, halfY, rotation_euler _ hy, rotation_euler _ hy, Real.cos_pi_div_four,
    Real.sin_pi_div_four, Real.cos_pi_div_two, Real.sin_pi_div_two]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [pull, Matrix.mul_apply, Fin.sum_univ_two, edgeX, edgeY, edgeUp,
        edgeDown, edgeZ, Matrix.one_apply, Complex.real_smul, I_mul_I]
  all_goals ring_nf
  all_goals norm_num [hs, I_sq, show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  all_goals ring

/-- Effect of one complete sequence of Table I. The second observable is
up, down, or their difference. -/
def tableEffect (U : Q) (firstWait : Bool) (V F : Q) : T :=
  let last := pull (V ⊗ₖ V) (F ⊗ₖ (1:Q))
  let mid := pull (edgeUp ⊗ₖ (1:Q)) (pull exchangeStep last)
  pull (U ⊗ₖ U) (if firstWait then pull exchangeStep mid else mid)

private theorem pull_pair (A B C D : Q) :
    pull (A ⊗ₖ B) (C ⊗ₖ D) = pull A C ⊗ₖ pull B D := by
  simp only [pull, conjTranspose_kronecker, ← mul_kronecker_mul]

private theorem table_effect (U : Q) (s : Bool) (V F : Q) (hv : Vᴴ * V = 1) :
    tableEffect U s V F = if s then pull U (pull V F) ⊗ₖ pull U edgeUp
      else pull U edgeUp ⊗ₖ pull U (pull V F) := by
  have hup : pull edgeUp 1 = edgeUp := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [pull,edgeUp,Matrix.mul_apply,Fin.sum_univ_two]
  have he (A B : Q) : pull exchangeStep (A ⊗ₖ B) = B ⊗ₖ A := exchange_effect A B
  have h1 (A : Q) : pull 1 A = A := by simp [pull]
  have hV : pull V 1 = 1 := by simpa [pull]
  cases s <;> simp only [tableEffect, pull_pair, hV, he, hup, h1, Bool.false_eq_true,
    ite_false, ite_true]

/-- Sequence order from Table I, with separate first-row outputs. -/
def tableOperations : Fin 16 → T :=
  let E := tableEffect
  ![E 1 false 1 edgeUp, E 1 false 1 edgeDown, E 1 true 1 edgeDown,
    E halfY false 1 edgeUp, E 1 false quarterY edgeZ, E 1 false quarterX edgeZ,
    E 1 true quarterY edgeZ, E 1 true quarterX edgeZ,
    E halfY true quarterY edgeZ, E halfY true quarterX edgeZ,
    E halfY false quarterY edgeZ, E halfY false quarterX edgeZ,
    E quarterY false 1 edgeZ, E quarterX false 1 edgeZ,
    E quarterY false quarterX edgeZ, E quarterX false quarterY edgeZ]

/-- Every word of Table I has the population or signed difference used
by the reconstruction. -/
theorem table_sequences (ρ : T) :
    (fun i => (ρ * tableOperations i).trace) = tableI ρ := by
  obtain ⟨ux,xz,xu,xx⟩ := pulseX
  obtain ⟨uy,yz,yu,yy,hu,hx,hy⟩ := pulseY
  have u1 : (1:Q)ᴴ * 1 = 1 := by simp
  have h1 (A : Q) : pull 1 A = A := by simp [pull]
  funext i
  fin_cases i <;>
    simp [tableOperations, tableI, table_effect _ _ _ _ ux, table_effect _ _ _ _ uy,
      table_effect _ _ _ _ u1, h1, xz, xu, xx, yz, yu, yy, hu, hx, hy, pairRead]

end
end QatlibQuantumMeasurement.Papers.EdgeBlock08
