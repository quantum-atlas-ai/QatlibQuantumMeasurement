module

public import QatlibQuantumMeasurement.Papers.DetectorMitig19.Correction
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The coherent binary detector in Eqs. (30)–(32)

The two residual effects are opposites. Their operational distance is the
largest absolute expectation of the first effect. A phase-aligned equatorial
state attains it, including when the residual vanishes.
-/

open Matrix QatlibQuantumMeasurement.Concepts.AssignmentMatrix
open scoped ComplexOrder ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.DetectorMitig19

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

/-- The difference of the two outcome laws in (30) after dropping both
off-diagonal terms. -/
public noncomputable def coherentResidual (z : ℂ) (ρ : Q) : Fin 2 → ℝ :=
  let r := (ρ * !![0, z; conj z, 0]).trace.re
  ![r, -r]

private lemma phase (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ z = ‖z‖ * u := by
  by_cases hz : z = 0
  · exact ⟨1, by simp, by simp [hz]⟩
  · refine ⟨z / ‖z‖, by simp [hz], ?_⟩
    exact (mul_div_cancel₀ _ (show (‖z‖ : ℂ) ≠ 0 by simp [hz])).symm

private lemma equatorial_bound (ρ : Q) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    {u : ℂ} (hu : ‖u‖ = 1) :
    0 ≤ (1 : ℝ) + (ρ 0 1 * conj u + ρ 1 0 * u).re := by
  have he : star ![u, (1 : ℂ)] ⬝ᵥ ρ.mulVec ![u, 1] =
      ρ.trace + (ρ 0 1 * conj u + ρ 1 0 * u) := by
    have hc : conj u * u = 1 := by rw [Complex.conj_mul', hu]; simp
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.trace]
    linear_combination ρ 0 0 * hc
  have h := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ).2 ![u, 1]
  rw [he, ht] at h
  exact (Complex.nonneg_iff.mp h).1

private lemma residual_variation (z u : ℂ) (hz : z = ‖z‖ * u) (ρ : Q) :
    tv (coherentResidual z ρ) 0 = ‖z‖ * |(ρ 0 1 * conj u + ρ 1 0 * u).re| := by
  have he : (ρ * !![0, z; conj z, 0]).trace =
      (‖z‖ : ℂ) * (ρ 0 1 * conj u + ρ 1 0 * u) := by
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two]
    conv_lhs => rw [hz]
    rw [map_mul, Complex.conj_ofReal]
    ring
  simp only [coherentResidual, he, tv, Fin.sum_univ_two, Pi.zero_apply, sub_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, abs_neg, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, abs_mul, abs_of_nonneg (norm_nonneg z)]
  ring

/-- Operational distance in Eq. (31). The bound holds over the entire density
matrix domain and the displayed maximum is achieved. -/
public theorem coherent_distance_eq31 (z : ℂ) :
    IsGreatest {d : ℝ | ∃ ρ : Q, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      tv (coherentResidual z ρ) 0 = d} ‖z‖ := by
  obtain ⟨u, hu, hz⟩ := phase z
  constructor
  · let v : Fin 2 → ℂ := ![u, 1]
    let ρ : Q := (1 / 2 : ℝ) • vecMulVec v (star v)
    have hc : u * conj u = 1 := by rw [Complex.mul_conj', hu]; simp
    refine ⟨ρ, (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ?_, ?_⟩
    · unfold ρ
      rw [trace_smul, trace_vecMulVec]
      norm_num [v, dotProduct, Fin.sum_univ_two, hc, Complex.real_smul]
    · rw [residual_variation z u hz]
      have he : ρ 0 1 * conj u + ρ 1 0 * u = 1 := by
        simp [ρ, v, vecMulVec, Complex.real_smul]
        linear_combination hc
      simp [he]
  · rintro _ ⟨ρ, hp, ht, rfl⟩
    rw [residual_variation z u hz]
    apply mul_le_of_le_one_right (norm_nonneg _)
    have h1 := equatorial_bound ρ hp ht hu
    have h2 := equatorial_bound ρ hp ht (show ‖-u‖ = 1 by simpa using hu)
    simp only [map_neg, mul_neg, Complex.add_re, Complex.neg_re] at h1 h2 ⊢
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The first equality in (31). The two absolute column sums have numerators
1 + p − q and 1 + q − p before taking their maximum. -/
public theorem binary_norm_eq31 (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 1 - p - q ≠ 0) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p, q; p, 1 - q]
    columnNorm A⁻¹ = (1 + |p - q|) / |p + q - 1| := by
  intro A
  have hc : columnNorm A⁻¹ =
      max (∑ i, |A⁻¹ i 0|) (∑ i, |A⁻¹ i 1|) := by
    apply le_antisymm
    · apply Finset.sup'_le
      intro b _
      fin_cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact max_le (column_le _ _) (column_le _ _)
  rw [hc, show A⁻¹ = _ from (binary_correction_eq13 p q).2.2 hd]
  simp only [Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, abs_mul, abs_neg,
    abs_of_nonneg hp.1, abs_of_nonneg hq.1, abs_of_nonneg (sub_nonneg.mpr hq.2),
    abs_of_nonneg (sub_nonneg.mpr hp.2), abs_inv, ← mul_add]
  rw [← mul_max_of_nonneg _ _ (inv_nonneg.mpr (abs_nonneg _)),
      show max (1 - q + p) (q + (1 - p)) = 1 + |p - q| by
        rw [abs_eq_max_neg, add_max]
        congr 1 <;> ring,
      div_eq_inv_mul, show 1 - p - q = -(p + q - 1) by ring, abs_neg]

/-- The binary error estimate (32) for observed frequencies, before any
optional projection. The empirical radius is the one used in (24). -/
public theorem binary_certificate_eq32 (p q : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1)
    (hq : q ∈ Set.Icc (0 : ℝ) 1) (hd : 1 - p - q ≠ 0)
    (ρ : Q) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (z : ℂ) (ideal frequencies : Fin 2 → ℝ) (ε : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p, q; p, 1 - q]
    tv frequencies (A *ᵥ ideal + coherentResidual z ρ) ≤ ε →
      tv (A⁻¹ *ᵥ frequencies) ideal ≤ (1 + |p - q|) / |p + q - 1| * (‖z‖ + ε) := by
  intro A h
  have hi : IsUnit A.det := (binary_correction_eq13 p q).2.1.mpr hd
  have hm : tv (A *ᵥ ideal + coherentResidual z ρ) (A *ᵥ ideal) ≤ ‖z‖ := by
    simpa [tv] using (coherent_distance_eq31 z).2
      (show tv (coherentResidual z ρ) 0 ∈ _ from ⟨ρ, hρ, ht, rfl⟩)
  rw [add_comm ‖z‖, ← binary_norm_eq31 p q hp hq hd]
  exact correction_certificate_eq24 A hi ideal _ frequencies _ ε hm h

end QatlibQuantumMeasurement.Papers.DetectorMitig19
