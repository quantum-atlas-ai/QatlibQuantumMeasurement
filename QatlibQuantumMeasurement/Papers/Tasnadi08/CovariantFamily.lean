module

public import QatlibQuantumMeasurement.Papers.Tasnadi08.SphereMoments
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# The family of equivariant measurements in Eqs. (48)–(52)

On the sphere the density is twice the rank-one Bloch state. The
interpolated density mixes that effect with the identity. Equivariance
is formulated on outcome laws, using preservation of area and of the
Bloch scalar product by the simultaneous change of coordinates.
-/

open MeasureTheory Matrix Complex
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.Tasnadi08

local notation "V" => Fin 3 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

/-- Twice the Bloch state matrix. -/
@[expose] public noncomputable def twiceState (s : V) : M :=
  !![1 + s 2, s 0 - I * s 1; s 0 + I * s 1, 1 - s 2]

/-- Density with respect to normalized area in Eq. (52). -/
@[expose] public noncomputable def qDensity (a : ℝ) (s : V) : M :=
  (a : ℂ) • twiceState s + ((1-a : ℝ) : ℂ) • (1 : M)

private theorem positive_unit (s : V) (hs : ∑ i, s i ^ 2 = 1) :
    (twiceState s).PosSemidef := by
  have herm : (twiceState s)ᴴ = twiceState s := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twiceState,sub_eq_add_neg]
  have eq : (twiceState s)ᴴ * twiceState s = (2 : ℂ) • twiceState s := by
    rw [herm]
    have hn : (s 0 : ℂ)^2 + (s 1 : ℂ)^2 + (s 2 : ℂ)^2 = 1 := by
      rw [Fin.sum_univ_three] at hs
      exact_mod_cast hs
    ext i j
    fin_cases i <;> fin_cases j <;> simp [twiceState,mul_apply,Fin.sum_univ_two] <;>
      first | ring1 | linear_combination hn - (s 1 : ℂ)^2 * I_sq
  have h := (posSemidef_conjTranspose_mul_self (twiceState s)).smul
    (show 0 ≤ (2 : ℂ)⁻¹ by positivity)
  rwa [eq,inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)] at h

/-- Positivity of the operator densities in (48) and (52). -/
public theorem qDensity_positive {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (p : ℝ × ℝ) :
    (qDensity a (sphereVec p)).PosSemidef := by
  apply PosSemidef.add
  · exact (positive_unit _ (sphereVec_normSq p)).smul (by exact_mod_cast ha.1)
  · exact PosSemidef.one.smul (by exact_mod_cast sub_nonneg.mpr ha.2)

/-- Born rule (51), also for all the scalar mixtures of Eq. (52). -/
public theorem qDensity_born (a : ℝ) (r s : V) :
    (((2 : ℂ)⁻¹ • twiceState r) * qDensity a s).trace =
      (sphereDensity (a • r) s : ℂ) := by
  simp only [trace,Fin.sum_univ_two,diag_apply,mul_apply]
  simp [twiceState,qDensity,Fin.sum_univ_three,sphereDensity]
  linear_combination -(a : ℂ) * r 1 * s 1 * I_sq

/-- Each law from Eq. (52) is normalized. -/
public theorem qDensity_normalized {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {r : V} (hr : ∑ i, r i ^ 2 ≤ 1) : IsProbabilityMeasure (outcomeMeasure (a • r)) := by
  apply isProbabilityMeasure_outcomeMeasure
  simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum]
  exact le_trans (mul_le_of_le_one_left (by positivity) (pow_le_one₀ ha.1 ha.2)) hr

/-- The outcome-law version of (49) for any simultaneous rotation
preserving spherical area and pairings, including the noisy family. -/
public theorem rotated_events (a : ℝ) (r r' : V) (R : ℝ × ℝ → ℝ × ℝ)
    (hR : MeasurePreserving R sphereAreaMeasure sphereAreaMeasure)
    (hpair : ∀ᵐ p ∂sphereAreaMeasure,
      ∑ i, r' i * sphereVec (R p) i = ∑ i, r i * sphereVec p i) :
    (outcomeMeasure (a • r)).map R = outcomeMeasure (a • r') := by
  let f := fun p => ENNReal.ofReal (sphereDensity (a • r') (sphereVec p))
  have hf : Measurable f := by
    apply ENNReal.measurable_ofReal.comp
    unfold sphereDensity
    simp only [Fin.sum_univ_three,sphereVec]
    fun_prop
  ext S hS
  rw [Measure.map_apply hR.measurable hS,outcomeMeasure,outcomeMeasure,
    withDensity_apply _ (hR.measurable hS),withDensity_apply _ hS,
    ← (hR.restrict_preimage hS).lintegral_comp hf]
  apply lintegral_congr_ae
  filter_upwards [ae_restrict_of_ae hpair] with p hp
  simp only [f,sphereDensity,Pi.smul_apply,smul_eq_mul,mul_assoc,← Finset.mul_sum,hp]

/-- Already on the north-pole input, the first moments identify the
mixing parameter. Equivariance alone does not determine the POVM. -/
public theorem family_distinct {a b : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    (hb : b ∈ Set.Icc (0 : ℝ) 1)
    (h : outcomeMeasure (a • ![0,0,1]) = outcomeMeasure (b • ![0,0,1])) : a = b := by
  have m (x : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) :
      ∫ p, sphereVec p 2 ∂outcomeMeasure (x • ![0,0,1]) = x/3 := by
    rw [outcomeMeasure_coord_mean]
    · simp
    · simp [Fin.sum_univ_three]
      exact le_trans (abs_of_nonneg hx.1).le hx.2
  have e := m a ha
  rw [h,m b hb] at e
  linarith

end QatlibQuantumMeasurement.Papers.Tasnadi08
