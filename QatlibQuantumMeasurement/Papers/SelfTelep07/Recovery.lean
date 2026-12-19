module

public import QatlibQuantumMeasurement.Papers.SelfTelep07.SelfTeleportation
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-!
# Coherent recovery and the fidelity calculation in Eq. (2)

The local vector in each sector can include spectator indices. The
measurement label consists of an entire family of unitaries. Recovery
acts on every accepted block, without reading out the sector index.
The accepted vector is normalized when computing the conditional fidelity.
-/

open Matrix Finset

namespace QatlibQuantumMeasurement.Papers.SelfTelep07

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] in
/-- The recovery in step (III) cancels the conjugate unitary in each
block of step (II). This holds for every complete measurement label. -/
public theorem coherent_recovery_eq2 (k : ι → ℕ) (U : ∀ i, Matrix (Fin (k i)) (Fin (k i)) ℂ)
    (hu : ∀ i, (U i)ᴴ * U i = 1)
    (A : Finset ι) (v : ∀ i, Fin (k i) → ℂ) :
    let before := fun i => if i ∈ A then (U i)ᴴᵀ *ᵥ v i else 0
    (fun i => (U i)ᵀ *ᵥ before i) = fun i => if i ∈ A then v i else 0 := by
  intro before
  funext i
  by_cases hi : i ∈ A
  · have ht := congrArg Matrix.transpose (hu i)
    rw [Matrix.transpose_mul, Matrix.transpose_one] at ht
    simp only [before, hi, ↓reduceIte, Matrix.mulVec_mulVec, ht, Matrix.one_mulVec]
  · simp [before, hi]

/-- Given the orthogonal branch decomposition in (1), projection has
probability ∑ aᵢ². If this probability is nonzero, the normalized vector
in (2) has squared overlap ∑ aᵢ² with the original unit vector. -/
public theorem accepted_fidelity_eq2 {κ : ι → Type*} [∀ i, Fintype (κ i)]
    (v : ∀ i, κ i → ℂ) (a : ι → ℝ) (A : Finset ι)
    (hv : ∀ i, star (v i) ⬝ᵥ v i = 1) (ha : ∑ i, a i ^ 2 = 1) :
    let target := fun i => (a i : ℂ) • v i
    let accepted := fun i => if i ∈ A then target i else 0
    let s := successProbability A a
    (∑ i, star (target i) ⬝ᵥ target i) = 1 ∧
    (∑ i, star (accepted i) ⬝ᵥ accepted i) = (s : ℂ) ∧
    (0 < s →
      let out := fun i => ((Real.sqrt s : ℂ)⁻¹) • accepted i
      (∑ i, star (out i) ⬝ᵥ out i) = 1 ∧
      ‖∑ i, star (target i) ⬝ᵥ out i‖ ^ 2 = s) := by
  intro target accepted s
  have hterm (i : ι) : star (target i) ⬝ᵥ target i = (↑(a i ^ 2) : ℂ) := by
    simp [target, star_smul, smul_dotProduct, dotProduct_smul, hv, pow_two]
  have ht : ∑ i, star (target i) ⬝ᵥ target i = 1 := by
    simp only [hterm, ← Complex.ofReal_sum, ha, Complex.ofReal_one]
  have hs : ∑ i, star (accepted i) ⬝ᵥ accepted i = (s : ℂ) := by
    simp only [s, successProbability, Complex.ofReal_sum, ← hterm]
    rw [← Finset.sum_filter_of_ne (p := fun i => i ∈ A) (by
      intro i _ hi
      by_contra h
      simp [accepted, h] at hi)]
    simp only [filter_mem_eq_inter, univ_inter]
    exact sum_congr rfl fun i hi => by simp [accepted, hi]
  have hcross : ∑ i, star (target i) ⬝ᵥ accepted i = (s : ℂ) := by
    rw [← hs]
    exact sum_congr rfl fun i _ => by by_cases hi : i ∈ A <;> simp [accepted, hi]
  refine ⟨ht, hs, fun hpos => ?_⟩
  intro out
  have hsq : ((Real.sqrt s : ℂ) ^ 2) = (s : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hpos.le]
  have hn : (Real.sqrt s : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hpos).ne'
  constructor
  · simp only [out, star_smul, Complex.star_def, map_inv₀, Complex.conj_ofReal,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum, hs]
    rw [← hsq]
    field_simp
  · simp only [out, dotProduct_smul, smul_eq_mul, ← Finset.mul_sum, hcross]
    rw [← hsq, sq (Real.sqrt s : ℂ), inv_mul_cancel_left₀ hn]
    simp [Real.sq_sqrt hpos.le]

end QatlibQuantumMeasurement.Papers.SelfTelep07
