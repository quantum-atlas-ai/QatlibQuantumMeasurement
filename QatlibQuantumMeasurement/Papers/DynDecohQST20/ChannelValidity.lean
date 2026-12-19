module

public import QatlibQuantumMeasurement.Papers.DynDecohQST20.Observables
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-!
# The positivity assertion after (11) and (24)

Distinct positive rates imply neither positivity condition. At time 1
the leading block below has three off-diagonal entries of modulus less
than 1 but negative determinant.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

private noncomputable def block : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,9/10,4/5; 9/10,1,1/10; 4/5,1/10,1]

private theorem indefinite : ¬ block.PosSemidef := by
  intro h
  have hdet : block.det = -79/250 := by norm_num [block,Matrix.det_fin_three]
  have he := h.det_nonneg
  rw [hdet] at he
  have hreal := (Complex.nonneg_iff.mp he).1
  norm_num [div_eq_mul_inv] at hreal

private theorem log_rates {n : ℕ} {a : Fin n → ℝ} (h : ∀ i, 1 < a i)
    (hi : Function.Injective a) :
    (∀ i, 0 < Real.log (a i)) ∧ Function.Injective (fun i => Real.log (a i)) := by
  exact ⟨fun i => Real.log_pos (h i), fun i j e => hi
    (Real.log_injOn_pos (lt_trans zero_lt_one (h i)) (lt_trans zero_lt_one (h j)) e)⟩

/-- The qutrit matrix in (11) can violate condition (2.1) at time 1. -/
public theorem qutrit_not_positive :
    ∃ a : Fin 3 → ℝ, (∀ i, 0 < a i) ∧ Function.Injective a ∧
      ¬ (multiplier3 a 1).PosSemidef := by
  let u : Fin 3 → ℝ := ![10/9,5/4,10]
  have h := log_rates (a := u) (by intro i; fin_cases i <;> norm_num [u])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [u])
  refine ⟨fun i => Real.log (u i),h.1,h.2,?_⟩
  have he : multiplier3 (fun i => Real.log (u i)) 1 = block := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [u,multiplier3,decayFactor,Real.exp_neg,Real.exp_log,block]
  rw [he]
  exact indefinite

/-- The leading principal submatrix of (24) gives the same obstruction
even when all six rates are pairwise distinct and positive. -/
public theorem four_level_not_positive :
    ∃ a : Fin 6 → ℝ, (∀ i, 0 < a i) ∧ Function.Injective a ∧
      ¬ (multiplier4 a 1).PosSemidef := by
  let u : Fin 6 → ℝ := ![10/9,5/4,2,10,3,4]
  have h := log_rates (a := u) (by intro i; fin_cases i <;> norm_num [u])
    (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [u])
  refine ⟨fun i => Real.log (u i),h.1,h.2,fun hp => ?_⟩
  have he : (multiplier4 (fun i => Real.log (u i)) 1).submatrix
      Fin.castSucc Fin.castSucc = block := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [u,multiplier4,decayFactor,Real.exp_neg,Real.exp_log,block]
  apply indefinite
  rw [← he]
  exact hp.submatrix Fin.castSucc

end QatlibQuantumMeasurement.Papers.DynDecohQST20
