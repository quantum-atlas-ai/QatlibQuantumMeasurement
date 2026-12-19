module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.TableData
public import Qatlib.Foundations.Operator.Matrices.MatrixAlgebra.CliffordWalk.Euler
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Waiting for the two-spin exchange in Table I

The dimensionless Hamiltonian of Eq. (3.1) is twice the swap minus one.
At gτ = π/4 the exponential is the swap times a phase.
-/

open Matrix Complex
open scoped Matrix.Norms.L2Operator Kronecker ComplexConjugate
open Qatlib.Foundations.MatrixAlgebra.CliffordWalk (exp_euler)

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

noncomputable section

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ
local notation "T" => Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ

def edgeSwap : T := fun i j => if i.swap = j then 1 else 0

def edgeZ := edgeUp - edgeDown

def exchangeCoupling : T := edgeX ⊗ₖ edgeX + edgeY ⊗ₖ edgeY + edgeZ ⊗ₖ edgeZ

def exchangeStep : T := NormedSpace.exp ((-Real.pi/4) • (I • exchangeCoupling))

private lemma swap_left (A : T) (i j) : (edgeSwap * A) i j = A i.swap j := by
  simp [Matrix.mul_apply, edgeSwap, ite_mul]

private lemma swap_right (A : T) (i j) : (A * edgeSwap) i j = A i j.swap := by
  have hh (x : Fin 2 × Fin 2) : x.swap = j ↔ x = j.swap := by
    constructor <;> intro h <;> simpa using congrArg Prod.swap h
  simp [Matrix.mul_apply, edgeSwap, hh, mul_ite]

private lemma swap_square : edgeSwap * edgeSwap = 1 := by
  ext i j
  rw [swap_left]
  simp [edgeSwap, Matrix.one_apply]

private lemma exchange_gen : exchangeCoupling = (2:ℝ) • edgeSwap - 1 := by
  ext ⟨i,j⟩ ⟨k,l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    norm_num [exchangeCoupling, edgeX, edgeY, edgeZ, edgeUp, edgeDown, edgeSwap,
      Matrix.one_apply, Complex.real_smul, I_mul_I]

/-- Exact wait at gτ=π/4, including the phase in the propagator. -/
theorem exchange_swap :
    ∃ c : ℂ, conj c * c = 1 ∧ exchangeStep = c • edgeSwap := by
  let : NormedAlgebra ℚ T := NormedAlgebra.restrictScalars ℚ ℝ T
  have hs : (-Real.pi/4) • (I • exchangeCoupling) =
      (Real.pi/4) • (I • (1:T)) + (-Real.pi/2) • (I • edgeSwap) := by
    rw [exchange_gen]
    ext i j
    simp [Complex.real_smul]
    ring
  have hc : Commute ((Real.pi/4) • (I • (1:T))) ((-Real.pi/2) • (I • edgeSwap)) :=
    ((((Commute.one_left edgeSwap).smul_left I).smul_right I).smul_left _).smul_right _
  refine ⟨(Real.sqrt 2:ℂ)/2 - I*((Real.sqrt 2:ℂ)/2), ?_, ?_⟩
  · have h : (Real.sqrt 2:ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    norm_num
    ring_nf
    norm_num [I_sq, h, show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  · rw [exchangeStep, hs, NormedSpace.exp_add_of_commute hc,
      exp_euler _ (one_mul _), exp_euler _ swap_square, Real.cos_pi_div_four,
      Real.sin_pi_div_four, neg_div, Real.sin_neg, Real.cos_neg,
      Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp only [zero_smul, zero_add, neg_smul, one_smul, Matrix.add_mul,
      Matrix.smul_mul, Matrix.mul_neg, Matrix.one_mul]
    ext i j
    simp [Complex.real_smul, smul_smul]
    ring_nf

/-- Pull a pair of local observables back through the full exchange wait. -/
theorem exchange_effect (A B : Q) :
    exchangeStepᴴ * (A ⊗ₖ B) * exchangeStep = B ⊗ₖ A := by
  obtain ⟨c, hc, h⟩ := exchange_swap
  have hh : edgeSwapᴴ = edgeSwap := by
    ext i j
    have he : j.swap = i ↔ i.swap = j := by
      constructor <;> intro ht <;> simpa using (congrArg Prod.swap ht).symm
    simp [Matrix.conjTranspose_apply, edgeSwap, he, apply_ite (starRingEnd ℂ)]
  rw [h, Matrix.conjTranspose_smul, hh, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul, Complex.star_def, hc, one_smul]
  ext i j
  rw [swap_right, swap_left]
  simp [mul_comm]

end
end QatlibQuantumMeasurement.Papers.EdgeBlock08
