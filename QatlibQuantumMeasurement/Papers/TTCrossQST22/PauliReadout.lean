module

public import QatlibQuantumMeasurement.Papers.TTCrossQST22.SampledTrain
public import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness
public import QatlibQuantumMeasurement.Papers.IncompLowRank15.PauliSettingKernel
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# Pauli readout and exact reconstruction, Eqs. (3)–(4) and (16)

First convert individual basis probabilities into masked parity
expectations. The axially trivial sites may be measured arbitrarily.
The cross algorithm acts on these coefficients divided by 2^N.
-/

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

open Matrix Complex CSQST10 IncompLowRank15
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliMatrix)
open scoped ComplexOrder

noncomputable section

variable {n : ℕ}
local notation "M" => Matrix (Basis n) (Basis n) ℂ

def basisOf (w : Word n) : Setting n := fun i =>
  if w i = 2 then 1 else if w i = 3 then 2 else 0

def supportOf (w : Word n) := fun i => decide (w i ≠ 0)

private lemma joint (w : Word n) : pauliWMat w = maskedPauli (basisOf w) (supportOf w) := by
  ext x y
  simp only [pauliWMat,pauliW,maskedPauli,tensorMatrix,Matrix.of_apply]
  apply Finset.prod_congr rfl
  intro i _
  have h (a : Fin 4) : pauli1 a =
      if decide (a ≠ 0) then pauliMatrix (if a = 2 then 1 else if a = 3 then 2 else 0) else 1 := by
    fin_cases a <;> rfl
  rw [h]
  rfl

/-- A single setting returns every moment obtained by replacing
any subset of axes by the identity. -/
theorem parity_readout (ρ : M) (w : Word n) :
    (ρ * pauliWMat w).trace.re =
      ∑ o, maskedSign (supportOf w) o * born ρ (basisOf w) o := by
  rw [joint,masked_expectation_eq]

def coeff (ρ : M) (w : Word n) := (ρ * pauliWMat w).trace / (2:ℂ)^n
def synthesis (a : Word n → ℂ) : M := ∑ w, a w • pauliWMat w

/-- Eqs. (3)–(4) with the output of the recursive evaluator. -/
theorem read_density {χ : ℕ} (s : Samples 1 n) (ρ : M)
    (h : s.valid χ (Matrix.of fun _ w => coeff ρ w)) :
    synthesis (s.read 0) = ρ := by
  rw [s.read_exact _ h]
  have he := pauliW_completeness_unbiased ρ
  rw [Fintype.card_fin,Finset.smul_sum] at he
  simpa [synthesis,coeff,hsInner_eq_trace,smul_smul,div_eq_inv_mul] using he

/-- The normalized Pauli synthesis preserves the coefficient pairing
up to the factor 2^n. -/
theorem trace_pair (a b : Word n → ℂ) :
    ((synthesis a)ᴴ * synthesis b).trace / (2:ℂ)^n = ∑ w, star (a w) * b w := by
  have ho (u v : Word n) :
      (pauliWMat u * pauliWMat v).trace = if u=v then (2:ℂ)^n else 0 := by
    rw [← hsInner_eq_trace]
    simpa only [pauliWMat,Fintype.card_fin] using pauliW_pauli1_hsInner u v
  unfold synthesis
  rw [conjTranspose_sum,Finset.sum_mul,trace_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [conjTranspose_smul,pauliW_hermitian,Finset.mul_sum,trace_sum]
  simp [trace_smul,ho]
  field_simp

/-- Eq. (16) as an identity for the square of the RMS. -/
theorem pauli_mean_square (ρ : M) (hh : ρ.IsHermitian) :
    (∑ w : Word n, ‖(ρ * pauliWMat w).trace‖^2) / (4:ℝ)^n =
      (ρ*ρ).trace.re / (2:ℝ)^n := by
  have hs := pauliW_parseval_real ρ
  simp only [hsInner_eq_trace,Fintype.card_fin] at hs
  have he : (ρ*ρ).trace.re = ∑ x, ∑ y, ‖ρ x y‖^2 := by
    simp only [trace,diag_apply,mul_apply,re_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hh.apply y x,star_def,mul_conj,ofReal_re,normSq_eq_norm_sq]
  rw [hs,he,show (4:ℝ) = 2*2 by norm_num,mul_pow]
  field_simp

end
end QatlibQuantumMeasurement.Papers.TTCrossQST22
