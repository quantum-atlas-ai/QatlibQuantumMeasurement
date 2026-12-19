module

public import QatlibQuantumMeasurement.Papers.DeltaQuench19.Postselection
public import Mathlib.Analysis.Real.Sqrt

/-!
# What the two responses of (S2) determine

The dimensionless coordinate is the selected amplitude contribution
divided by the unquenched reference amplitude. This keeps the factor
omitted in (3) and (S3) explicit.
-/

namespace QatlibQuantumMeasurement.Papers.DeltaQuench19

open Complex

variable {n : ℕ}

@[expose] public noncomputable def response (b ψ : Fin n → ℂ) (a : Fin n) (t : ℝ) : ℝ :=
  1 - postWeight b ψ a t / normSq (postAmp b ψ)

private theorem scaled (b ψ : Fin n → ℂ) (a : Fin n) (ht : postAmp b ψ ≠ 0) (t : ℝ) :
    response b ψ a t = 1 - normSq (1 + phase t * (component b ψ a / postAmp b ψ)) := by
  have hn : normSq (postAmp b ψ) ≠ 0 := by simpa using ht
  rw [response,weight_eq _ _ _ _ ht,mul_div_cancel_left₀ _ hn,mul_div_assoc]

/-- The imaginary component is determined. The real component enters as a
distance to 1/2, even after accounting for the common reference factor. -/
public theorem response_pair (b ψ : Fin n → ℂ) (a : Fin n) (ht : postAmp b ψ ≠ 0) :
    let p := response b ψ a (Real.pi / 2)
    let q := response b ψ a (-(Real.pi / 2))
    let z := component b ψ a / postAmp b ψ
    p - q = 4 * z.im ∧ 4 * (1-p-q) - (p-q)^2 = (2-4*z.re)^2 := by
  have hp : phase (Real.pi / 2) = I - 1 := by
    simp [phase, exp_pi_div_two_mul_I]
  have hq : phase (-(Real.pi / 2)) = -I - 1 := by
    simp [phase,neg_mul,exp_neg,exp_pi_div_two_mul_I]
  dsimp only
  rw [scaled b ψ a ht, scaled b ψ a ht, hp,hq]
  generalize component b ψ a / postAmp b ψ = z
  simp [normSq_apply]
  constructor <;> ring

/-- Sharp branch condition for the square root in Eq. (S3). -/
public theorem lower_branch_iff (b ψ : Fin n → ℂ) (a : Fin n) (ht : postAmp b ψ ≠ 0) :
    let p := response b ψ a (Real.pi / 2)
    let q := response b ψ a (-(Real.pi / 2))
    let z := component b ψ a / postAmp b ψ
    (2 - Real.sqrt (4 * (1-p-q) - (p-q)^2) = 4 * z.re) ↔ z.re ≤ 1/2 := by
  dsimp only
  rw [(response_pair b ψ a ht).2,Real.sqrt_sq_eq_abs]
  constructor
  · intro he
    linarith [abs_nonneg (2-4*(component b ψ a / postAmp b ψ).re)]
  · intro hz
    rw [abs_of_nonneg (by linarith : 0 ≤ 2-4*(component b ψ a / postAmp b ψ).re)]
    ring

/-- The same fixed postselection, two phase settings and the reference
weight give the wavefunction on the lower branch after restoring the
common scale and phase described before (S3). -/
public theorem one_postselection (b ψ : Fin n → ℂ) (ht : postAmp b ψ ≠ 0)
    (u : ℝ) (hu : u ≠ 0) (hb : ∀ a, b a = (u : ℂ))
    (h : ∀ a, (component b ψ a / postAmp b ψ).re ≤ 1/2) (a : Fin n) :
    let p := response b ψ a (Real.pi / 2)
    let q := response b ψ a (-(Real.pi / 2))
    ψ a = postAmp b ψ / (4 * (u : ℂ)) *
      ((2 - Real.sqrt (4 * (1-p-q) - (p-q)^2) : ℝ) + ((p-q : ℝ) : ℂ) * I) := by
  dsimp only
  rw [(lower_branch_iff b ψ a ht).mpr (h a), (response_pair b ψ a ht).1]
  push_cast
  rw [mul_assoc (4 : ℂ) _ I, ← mul_add, re_add_im, component, hb, conj_ofReal]
  have hn : (u : ℂ) ≠ 0 := by exact_mod_cast hu
  field_simp

end QatlibQuantumMeasurement.Papers.DeltaQuench19
