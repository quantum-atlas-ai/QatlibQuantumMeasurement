module

public import QatlibQuantumMeasurement.Papers.FerrieMLE18.PauliAdmissibility
import all QatlibQuantumMeasurement.Papers.FerrieMLE18.MatrixFidelity
import all QatlibQuantumMeasurement.Papers.SelfCalTomog12.Recovery
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# One nonzero cross likelihood does not imply inadmissibility

Theorem 1 of arXiv:1808.01072v1 allows one of the two cross likelihoods to
vanish. Measure a uniformly random Pauli axis once. Report the positive Z
state on outcome +Z and the negative Z state on every other outcome.

At the negative Z state the rule has zero Hilbert–Schmidt risk and every
outcome except +Z occurs. Any weak improvement must agree on those five
outcomes. At the positive Z state the remaining report is forced as well.
-/

open scoped ComplexOrder MatrixOrder
open Matrix Finset QatlibQuantumMeasurement.Papers.SelfCalTomog12

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

@[expose] public section

/-- Six effects of the random Pauli measurement in the order Z±, X±, Y±. -/
noncomputable def sixEffect (k : Fin 6) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1/3 : ℝ) • projector (pauliState k)

/-- One-shot probabilities for the six effects. -/
noncomputable def sixProb (ρ : Density) (k : Fin 6) : ℝ :=
  (ρ.val * sixEffect k).trace.re

/-- The first two coordinates in the Pauli alphabet encode the two pure reports. -/
noncomputable def pole (z : Bool) : Density :=
  ⟨bloch 0 0 (if z then 1 else -1), (bloch_psd_iff _ _ _).mpr (by cases z <;> norm_num),
    bloch_trace _ _ _⟩

/-- Report the positive pole only on +Z. -/
noncomputable def poleReport (k : Fin 6) : Density := if k = 0 then pole true else pole false

/-- Squared Hilbert–Schmidt loss for density matrices. -/
noncomputable def squaredLoss (ρ σ : Density) : ℝ := ((ρ.val - σ.val) ^ 2).trace.re

/-- The risk in Eq. (4) for this one-shot measurement and squared loss. -/
noncomputable def sixRisk (δ : Fin 6 → Density) (ρ : Density) : ℝ :=
  ∑ k, sixProb ρ k * squaredLoss ρ (δ k)

private lemma six_povm :
    (∀ k, (sixEffect k).PosSemidef) ∧ ∑ k, sixEffect k = 1 := by
  refine ⟨fun k => (projector_psd _).smul (by norm_num : (0 : ℝ) ≤ 1/3), ?_⟩
  have ha : (↑(Real.sqrt 2) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext i j
  rw [Matrix.sum_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [Fin.sum_univ_succ, sixEffect, projector, pauliState, Matrix.vecMulVec_apply,
      Matrix.one_apply, Complex.real_smul] <;> ring_nf
  all_goals norm_num [ha, Complex.I_sq]

private lemma six_formula (ρ : Density) (x y z : ℝ) (h : ρ.val = bloch x y z) :
    sixProb ρ = ![(1+z)/6,(1-z)/6,(1+x)/6,(1-x)/6,(1+y)/6,(1-y)/6] := by
  funext k
  unfold sixProb sixEffect
  rw [Matrix.mul_smul, Matrix.trace_smul, Complex.real_smul, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, h, projector, Matrix.mul_vecMulVec,
    Matrix.trace_vecMulVec, dotProduct_comm]
  have hp := congrFun (pauli_probabilities x y z) k
  rw [hp]
  fin_cases k <;> simp <;> ring

private lemma six_injective : Function.Injective sixProb := by
  intro ρ σ he
  have hρ := as_bloch _ ρ.property.1.isHermitian ρ.property.2
  have hσ := as_bloch _ σ.property.1.isHermitian σ.property.2
  rw [six_formula _ _ _ _ hρ, six_formula _ _ _ _ hσ] at he
  have hz := congrFun he 0
  have hx := congrFun he 2
  have hy := congrFun he 4
  norm_num at hx hy hz
  apply Subtype.ext
  exact hρ.trans (Eq.trans (by congr 1 <;> linarith) hσ.symm)

private lemma loss_properties (ρ σ : Density) :
    0 ≤ squaredLoss ρ σ ∧ (squaredLoss ρ σ = 0 ↔ ρ = σ) := by
  let A := ρ.val - σ.val
  have hh : Aᴴ = A := (ρ.property.1.isHermitian.sub σ.property.1.isHermitian).eq
  have ht := Complex.nonneg_iff.mp (posSemidef_conjTranspose_mul_self A).trace_nonneg
  have he : squaredLoss ρ σ = (Aᴴ * A).trace.re := by rw [hh, squaredLoss, pow_two]
  rw [he]
  refine ⟨ht.1, fun hz => Subtype.ext (sub_eq_zero.mp ?_), fun h => ?_⟩
  · exact trace_conjTranspose_mul_self_eq_zero_iff.mp (Complex.ext hz ht.2.symm)
  · simp [A, h]

private lemma force_reports (δ : Fin 6 → Density) (h : ∀ ρ, sixRisk δ ρ ≤ sixRisk poleReport ρ) :
    δ = poleReport := by
  have hs := six_formula (pole false) 0 0 (-1) rfl
  have hn := six_formula (pole true) 0 0 1 rfl
  have hz (ρ : Density) : squaredLoss ρ ρ = 0 := (loss_properties _ _).2.mpr rfl
  have hs0 : sixRisk poleReport (pole false) = 0 := by
    refine sum_eq_zero fun k _ => ?_
    by_cases hk : k = 0
    · simp [hs, hk]
    · simp [poleReport, hk, hz]
  have hspos (k : Fin 6) (hk : k ≠ 0) : 0 < sixProb (pole false) k := by
    simp only [hs]
    fin_cases k <;> first | exact (hk rfl).elim | norm_num
  have hrest (k : Fin 6) (hk : k ≠ 0) : δ k = poleReport k := by
    have hnn (l : Fin 6) (_ : l ∈ (univ : Finset (Fin 6))) :
        0 ≤ sixProb (pole false) l * squaredLoss (pole false) (δ l) := by
      by_cases hl : l = 0
      · simp [hs, hl]
      · exact mul_nonneg (hspos l hl).le (loss_properties _ _).1
    have hele := (single_le_sum hnn (mem_univ k)).trans ((h _).trans hs0.le)
    have he := le_antisymm hele (hnn k (mem_univ k))
    have hzero := (mul_eq_zero.mp he).resolve_left (hspos k hk).ne'
    rw [poleReport, ite_eq_right hk]
    exact ((loss_properties _ _).2.mp hzero).symm
  funext k
  by_cases hk : k = 0
  · subst k
    have hh := h (pole true)
    unfold sixRisk at hh
    rw [← sum_erase_add _ _ (mem_univ 0), ← sum_erase_add _ _ (mem_univ 0)] at hh
    have hsums :
        (∑ k ∈ (univ : Finset (Fin 6)).erase 0, sixProb (pole true) k * squaredLoss (pole true) (δ k)) =
        ∑ k ∈ (univ : Finset (Fin 6)).erase 0, sixProb (pole true) k * squaredLoss (pole true) (poleReport k) :=
      sum_congr rfl fun k hk => by rw [hrest k (mem_erase.mp hk).1]
    rw [hsums, add_le_add_iff_left] at hh
    have ha : 0 < sixProb (pole true) 0 := by rw [hn]; norm_num
    have he := le_of_mul_le_mul_left hh ha
    have he0 : poleReport 0 = pole true := by simp [poleReport]
    rw [he0, hz] at he
    rw [he0]
    exact ((loss_properties _ _).2.mp (le_antisymm he (loss_properties _ _).1)).symm
  · exact hrest k hk

/-- Counterexample e003. The measurement is informationally complete, the
reports for +Z and +X are distinct and pure, and +X has positive probability
on the +Z report. No estimator dominates this rule on the qubit state space. -/
theorem erratum_e003_theorem_one :
    ((∀ k, (sixEffect k).PosSemidef) ∧ ∑ k, sixEffect k = 1) ∧
    Function.Injective sixProb ∧ poleReport 0 ≠ poleReport 2 ∧
    (∀ k, (poleReport k).val ^ 2 = (poleReport k).val) ∧
    0 < sixProb (poleReport 0) 2 ∧ sixProb (poleReport 2) 0 = 0 ∧
    ¬ ∃ δ : Fin 6 → Density, (∀ ρ, sixRisk δ ρ ≤ sixRisk poleReport ρ) ∧
      ∃ ρ, sixRisk δ ρ < sixRisk poleReport ρ := by
  have hs := six_formula (pole false) 0 0 (-1) rfl
  have hn := six_formula (pole true) 0 0 1 rfl
  refine ⟨six_povm, six_injective, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    have h := congrFun (congrArg sixProb he) 0
    norm_num [poleReport, hs, hn] at h
  · intro k
    rw [pow_two]
    unfold poleReport
    split
    · simpa [pole] using bloch_square 0 0 1
    · simpa [pole] using bloch_square 0 0 (-1)
  · norm_num [poleReport, hn]
  · norm_num [poleReport, hs]
  · rintro ⟨δ,h,ρ,hρ⟩
    rw [force_reports δ h] at hρ
    exact lt_irrefl _ hρ

end
end QatlibQuantumMeasurement.Papers.FerrieMLE18
