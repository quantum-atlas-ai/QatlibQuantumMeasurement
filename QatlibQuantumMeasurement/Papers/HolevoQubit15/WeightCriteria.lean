module

public import QatlibQuantumMeasurement.Papers.HolevoQubit15.HolevoBound
public import Mathlib.LinearAlgebra.Matrix.Notation

/-!
# Propositions IV.1 and IV.2

Use the trace differences of Lemma III.1. Testing diagonal weights
avoids inverting the positive semidefinite difference of inverse Fisher
matrices, which may be singular.
-/

namespace QatlibQuantumMeasurement.Papers.HolevoQubit15

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

private theorem scalar_cs_iff (s r z : ℝ) (hs : s ≤ z) (hr : r ≤ z) :
    CH s r z = s ↔ z = s := by
  by_cases h : r ≥ (z+s)/2
  · rw [CH_eq_CR h]
    constructor <;> intro he <;> linarith
  have hl := not_le.mp h
  have hgap : r < z := by linarith
  rw [CH_eq_CS_add hl hgap]
  have hp : 4 * (z-r) ≠ 0 := by linarith
  simp [div_eq_zero_iff, hp, sub_eq_zero]

/-- Eq. (65). The same scalar imaginary overlap determines the SLD
equality test at every positive weight. -/
public theorem sld_equality (s r z : M → ℝ) (h : ℝ)
    (hz : ∀ W, IsWeightMatrix W → z W = s W + 2 * Real.sqrt (det2 W) * |h|)
    (hr : ∀ W, IsWeightMatrix W → r W ≤ z W) :
    ((∀ W, IsWeightMatrix W → CH (s W) (r W) (z W) = s W) ↔ h = 0) ∧
      ((∃ W, IsWeightMatrix W ∧ CH (s W) (r W) (z W) = s W) ↔ h = 0) := by
  have one (W) (hw : IsWeightMatrix W) : CH (s W) (r W) (z W) = s W ↔ h = 0 := by
    have hp : 0 < Real.sqrt (det2 W) := Real.sqrt_pos.2 hw.2.2
    have hs : s W ≤ z W := by rw [hz W hw];exact le_add_of_nonneg_right (by positivity)
    rw [scalar_cs_iff _ _ _ hs (hr W hw), hz W hw]
    simp [hp.ne']
  have hi : IsWeightMatrix 1 := by norm_num [IsWeightMatrix]
  exact ⟨⟨fun ha => (one _ hi).mp (ha _ hi),fun he W hw => (one W hw).mpr he⟩,
    ⟨fun ⟨W,hw,he⟩ => (one W hw).mp he, fun he => ⟨1,hi,(one _ hi).mpr he⟩⟩⟩

private theorem stretch_zero (g h t : ℝ)
    (hreg : ∀ a : ℝ, 0 < a → a^2*g^2+h^2 ≤ a*|t|) : g = 0 := by
  by_contra hg
  let a := (|t|+1)/g^2
  have hp : 0 < a := by unfold a;positivity
  have ha : a*g^2 = |t|+1 := div_mul_cancel₀ _ (pow_ne_zero _ hg)
  nlinarith [hreg a hp, congrArg (a * ·) ha, sq_nonneg h]

/-- Eq. (63), using the rank-one gap representation of Appendix B.
The coordinates g and h absorb the positive determinant factor. -/
public theorem rld_equality (s r z : M → ℝ) (t g h : ℝ)
    (hz : ∀ W, IsWeightMatrix W → z W = s W + 2 * Real.sqrt (det2 W) * |t|)
    (hr : ∀ W, IsWeightMatrix W →
      z W-r W = W 0 0*g^2+2*W 0 1*g*h+W 1 1*h^2) :
    (∀ W, IsWeightMatrix W → CH (s W) (r W) (z W) = r W) ↔ g = 0 ∧ h = 0 := by
  have hi (W) (hw : IsWeightMatrix W) :
      CH (s W) (r W) (z W) = r W ↔
        W 0 0*g^2+2*W 0 1*g*h+W 1 1*h^2 ≤ Real.sqrt (det2 W)*|t| := by
    have hs : s W ≤ z W := by rw [hz W hw];exact le_add_of_nonneg_right (by positivity)
    rw [CH_eq_CR_iff hs]
    constructor <;> intro he <;> linarith [hz W hw, hr W hw]
  constructor
  · intro hall
    constructor
    · apply stretch_zero g h t
      intro a ha
      have hw : IsWeightMatrix !![a^2,0;0,1] := by simp [IsWeightMatrix];positivity
      simpa [det2, Real.sqrt_sq ha.le] using (hi _ hw).mp (hall _ hw)
    · apply stretch_zero h g t
      intro a ha
      have hw : IsWeightMatrix !![1,0;0,a^2] := by simp [IsWeightMatrix];positivity
      simpa [det2, Real.sqrt_sq ha.le, add_comm] using (hi _ hw).mp (hall _ hw)
  · rintro ⟨rfl,rfl⟩ W hw
    rw [hi W hw]
    simp
    positivity

end QatlibQuantumMeasurement.Papers.HolevoQubit15
