module
public import QatlibQuantumMeasurement.Papers.DerkaFinite97.AngularDesign
import Mathlib.Tactic.FieldSimp

/-! The exact hypothesis on the phase table in (6) and the fidelity bound
from the diagonal entries in (10). -/
@[expose] public section
namespace QatlibQuantumMeasurement.Papers.DerkaFinite97
open Matrix
open scoped ComplexConjugate ComplexOrder

/-- Diagonal completion by d rotations is valid under the required
Fourier orthogonality. No assumption about the subgroup spectrum is used. -/
theorem rotation_extension {D R : Type} [Fintype D] [Nonempty D] [DecidableEq D] [Fintype R]
    (U : D → D → ℂ) (E : R → Matrix D D ℂ)
    (hu : ∀ i j, ∑ s, U s i * conj (U s j) = if i = j then (Fintype.card D : ℂ) else 0)
    (he : ∀ r, (E r).PosSemidef) (hd : ∀ i, ∑ r, E r i i = 1) :
    let B := fun r s => (Fintype.card D : ℂ)⁻¹ •
      (diagonal (U s) * E r * (diagonal (U s))ᴴ)
    (∀ r s, (B r s).PosSemidef) ∧ (∑ r, ∑ s, B r s) = 1 := by
  intro B
  have hn : (Fintype.card D : ℂ) ≠ 0 := by positivity
  constructor
  · intro r s
    apply ((he r).mul_mul_conjTranspose_same _).smul
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.zero_le_real]
    positivity
  ext i j
  have hb (r s) : B r s i j =
      (Fintype.card D : ℂ)⁻¹ * (U s i * conj (U s j)) * E r i j := by
    simp only [B, Matrix.smul_apply, smul_eq_mul, diagonal_conjTranspose, mul_diagonal,
      diagonal_mul, Pi.star_apply, Complex.star_def]
    ring
  simp only [Matrix.sum_apply, hb, ← Finset.sum_mul, ← Finset.mul_sum, hu, one_apply]
  split
  · subst j
    rw [inv_mul_cancel₀ hn, one_mul, hd]
  · simp

/-- Apply (5) to the eigenvalues in (10), after rotating each effect
into its report's frame. Unitary conjugation preserves the total trace. -/
theorem qubit_bound {R : Type} [Fintype R] (N : ℕ)
    (E : R → Matrix (Fin (N+1)) (Fin (N+1)) ℂ)
    (he : ∀ r, (E r).PosSemidef) (ht : ∑ r, (E r).trace.re = N + (1:ℝ)) :
    (∑ r, ∑ i, (E r i i).re * ((i.val+1:ℝ) / ((N+2)*(N+1)))) ≤
      (N+1:ℝ)/(N+2) := by
  calc
    _ ≤ ∑ r, ∑ i, (E r i i).re * (1 / (N+2:ℝ)) := by
      refine Finset.sum_le_sum fun r _ => Finset.sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left ?_ (Complex.nonneg_iff.mp (he r).diag_nonneg).1
      field_simp
      have hi : (i.val:ℝ) ≤ N := by exact_mod_cast (Nat.le_of_lt_succ i.isLt)
      linarith
    _ = _ := by
      simp only [trace, diag_apply, Complex.re_sum] at ht
      rw [show (N+1:ℝ)/(N+2) = (N+1:ℝ) * (1/(N+2:ℝ)) by ring, ← ht]
      simp only [Finset.sum_mul]
end QatlibQuantumMeasurement.Papers.DerkaFinite97
