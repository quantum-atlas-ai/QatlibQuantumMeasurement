module
public import QatlibQuantumMeasurement.Papers.DerkaFinite97.AngularDesign
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! A global optimization of the adjacent-frequency score of (13). -/
@[expose] public section
namespace QatlibQuantumMeasurement.Papers.DerkaFinite97
open Matrix
open scoped ComplexOrder ComplexConjugate

private lemma entry (N : ℕ) (E : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (he : E.PosSemidef)
    (z : ℂ) (hz : ‖z‖ = 1) (i j : Fin (N+1)) :
    (z * E i j).re ≤ (E i i).re / 2 + (E j j).re / 2 := by
  open scoped MatrixOrder in
    obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp he.nonneg
  simp only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Finset.mul_sum, Complex.re_sum, Finset.sum_div, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun k _ => ?_
  rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self,
    ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re, Complex.ofReal_re,
    Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
  apply (Complex.re_le_norm _).trans
  rw [norm_mul, norm_mul, hz, one_mul, Complex.norm_conj]
  nlinarith [sq_nonneg (‖B k i‖ - ‖B k j‖)]

variable {N : ℕ} {A : Type} [Fintype A]

/-- The off-diagonal part of (13), with a factor two absorbed into the
conversion from the score to the fidelity (1+score)/2. -/
noncomputable def phaseScore (w : Fin N → ℝ)
    (E : A → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (z : A → ℂ) :=
  ∑ i, w i * ∑ a, (z a * E a i.castSucc i.succ).re

/-- The bound holds for all finite POVMs, including arbitrary-rank effects. -/
theorem phase_bound (w : Fin N → ℝ) (hw : ∀ i, 0 ≤ w i)
    (E : A → Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (he : ∀ a, (E a).PosSemidef)
    (hs : ∑ a, E a = 1) (z : A → ℂ) (hz : ∀ a, ‖z a‖ = 1) :
    phaseScore w E z ≤ ∑ i, w i := by
  have h (i : Fin (N+1)) : ∑ a, (E a i i).re = 1 := by
    rw [← Complex.re_sum, ← Matrix.sum_apply, hs]
    simp
  refine Finset.sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) ?_
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ =>
    entry N (E a) (he a) (z a) (hz a) i.castSucc i.succ)).trans
  rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_div, h, h]
  norm_num

noncomputable def seed (N : ℕ) (s i : Fin (N+1)) : ℂ :=
  (azimuthRoot N ^ i.val) ^ s.val

noncomputable def phaseEffect (N : ℕ) (s : Fin (N+1)) :=
  (((N+1:ℕ):ℂ)⁻¹) • vecMulVec (seed N s) (star (seed N s))

private theorem rootunit (N : ℕ) : ‖azimuthRoot N‖ = 1 := by
  have e : 2 * (Real.pi:ℂ) * Complex.I / ((N+1:ℕ):ℂ) =
      ((2 * Real.pi / (N+1:ℕ) : ℝ):ℂ) * Complex.I := by push_cast; ring
  rw [azimuthRoot, e, Complex.norm_exp_ofReal_mul_I]

private theorem self_seed (s i : Fin (N+1)) :
    seed N s i * conj (seed N s i) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp [seed, norm_pow, rootunit]

/-- The N+1 rotations are a projective POVM, and their phase reports
attain the global bound for every choice of the edge weights. -/
theorem phase_measurement (w : Fin N → ℝ) :
    (∀ s, (phaseEffect N s).PosSemidef ∧ phaseEffect N s * phaseEffect N s = phaseEffect N s) ∧
    (∑ s, phaseEffect N s) = 1 ∧
    (∀ s : Fin (N+1), ‖azimuthRoot N ^ s.val‖ = 1) ∧
    phaseScore w (phaseEffect N) (fun s => azimuthRoot N ^ s.val) = ∑ i, w i := by
  have hn : ((N+1:ℕ):ℂ) ≠ 0 := by exact_mod_cast N.succ_ne_zero
  have hi (s : Fin (N+1)) : star (seed N s) ⬝ᵥ seed N s = ((N+1:ℕ):ℂ) := by
    rw [dotProduct_comm, dotProduct]
    simp only [Pi.star_apply, Complex.star_def, self_seed]
    simp
  refine ⟨fun s => ⟨(posSemidef_vecMulVec_self_star _).smul ?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    positivity
  · unfold phaseEffect
    rw [Matrix.smul_mul, Matrix.mul_smul, vecMulVec_mul_vecMulVec, hi, vecMulVec_smul, smul_smul _ ((N+1:ℕ):ℂ),
      inv_mul_cancel₀ hn, one_smul]
  · ext i j
    simp only [phaseEffect, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec_apply,
      Pi.star_apply, Complex.star_def, seed, map_pow, ← mul_pow, ← Finset.mul_sum,
      Matrix.one_apply]
    have h := azimuth_sum N i j
    simp only [map_pow] at h
    rw [h]
    split <;> simp only [inv_mul_cancel₀ hn, mul_zero]
  · intro s
    simp [norm_pow, rootunit]
  · refine Finset.sum_congr rfl fun i _ => ?_
    have he (s : Fin (N+1)) :
        azimuthRoot N ^ s.val * phaseEffect N s i.castSucc i.succ = ((N+1:ℕ):ℂ)⁻¹ := by
      have hv : azimuthRoot N ^ s.val * seed N s i.castSucc = seed N s i.succ := by
        simp [seed, pow_succ', mul_pow]
      simp only [phaseEffect, Matrix.smul_apply, vecMulVec_apply, Pi.star_apply,
        Complex.star_def, smul_eq_mul]
      rw [mul_left_comm, ← mul_assoc (azimuthRoot N ^ s.val), hv, self_seed, mul_one]
    rw [← Complex.re_sum]
    simp only [he, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_inv_cancel₀ hn, Complex.one_re, mul_one]

end QatlibQuantumMeasurement.Papers.DerkaFinite97
