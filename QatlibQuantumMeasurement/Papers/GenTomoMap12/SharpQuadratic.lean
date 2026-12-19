module

public import QatlibQuantumMeasurement.Papers.GenTomoMap12.ThickAndStarTomography
import all QatlibQuantumMeasurement.Papers.GenTomoMap12.ThickAndStarTomography
import Mathlib.Tactic.Ring

/-!
# The phase-space part of the sharp quadratic inverse in Eqs. (27)–(28)

For a real, possibly signed Wigner function, the delta in (27) acts on a test
function by evaluation at the quadratic energy. We recover the Wigner function
pointwise by evaluating that functional on the phase from (28). A Gaussian
window is used only inside the proof. This establishes the classical step
invoked in the text before (28). The operator formula itself fails for a
resonant oscillator, as shown in ResonantQuantizer.lean.
-/

open MeasureTheory FourierTransform
open scoped FourierTransform

namespace QatlibQuantumMeasurement.Papers.GenTomoMap12

variable {N : ℕ}

local notation "E" => EuclideanSpace ℝ (Fin (2 * N))

/-- Eq. (27) for the purely quadratic Hamiltonian. Pairing with a test function
avoids treating the Dirac distribution as a Lebesgue density. -/
private noncomputable def sharpQuadPair
    (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (W : E → ℝ)
    (r : E) (φ : ℝ → ℂ) : ℂ :=
  (1 / ((2 * Real.pi) ^ N : ℝ) : ℝ) * ∫ y : E, (W y : ℂ) * φ (quadEnergy B r y)

private lemma gaussian_slice
    (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (W : E → ℝ)
    (hw : Continuous W) (hi : Integrable W) (r q : E) :
    (∫ x : ℝ, (thickQuadTomogram B W (gaussWindow 1) x r : ℂ) *
      Complex.exp (Complex.I * ((x - quadEnergy B r q : ℝ) : ℂ))) =
      windowFT (gaussWindow 1) (-1) * sharpQuadPair B W r
        (fun x => Complex.exp (Complex.I * ((x - quadEnergy B r q : ℝ) : ℂ))) := by
  let H := quadEnergy B r
  let g := gaussWindow 1
  let e : ℝ → ℂ := fun x => Complex.exp (Complex.I * ((x - H q : ℝ) : ℂ))
  let F : ℝ → E → ℂ := fun x y => (W y : ℂ) * (g (x - H y) : ℂ) * e x
  have hc : Continuous H := by
    unfold H quadEnergy
    simp only [dotProduct, Matrix.mulVec]
    fun_prop
  have hg := gaussian_window_and_coherent_tomogram_eq60_66.1 1 one_pos
  have hcG : Continuous g := by unfold g gaussWindow; fun_prop
  have hshift (a : ℝ) : ∫ x : ℝ, g (x - a) = 1 :=
    (integral_sub_right_eq_self g a).trans hg.2.1
  have hn (x : ℝ) (y : E) : ‖F x y‖ = ‖W y‖ * g (x - H y) := by
    simp only [F, e, norm_mul, Complex.norm_real, Complex.norm_exp_I_mul_ofReal, mul_one]
    rw [Real.norm_eq_abs (g _), abs_of_pos (hg.1 _)]
  have hint : Integrable (Function.uncurry F) (volume.prod volume) := by
    have hC : Continuous (Function.uncurry F) := by
      unfold Function.uncurry F e
      fun_prop
    refine (integrable_prod_iff' hC.aestronglyMeasurable).mpr ⟨?_, ?_⟩
    · refine Filter.Eventually.of_forall fun y => ?_
      exact ((integrable_of_integral_eq_one (hshift (H y))).const_mul ‖W y‖).mono'
        (hC.comp (continuous_id.prodMk continuous_const)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun x => (hn x y).le)
    · simp only [Function.uncurry_apply_pair, hn, integral_const_mul, hshift, mul_one]
      exact hi.norm
  have houter (x : ℝ) : (thickQuadTomogram B W g x r : ℂ) * e x =
      ((1 / (2 * Real.pi) ^ N : ℝ) : ℂ) * ∫ y : E, F x y := by
    unfold thickQuadTomogram
    push_cast
    rw [← integral_complex_ofReal, mul_assoc, ← integral_mul_const]
    congr 2
    ext y
    simp [F, H]
  have hinner (y : E) :
      (∫ x : ℝ, F x y) = windowFT g (-1) * ((W y : ℂ) * e (H y)) := by
    rw [← integral_add_right_eq_self _ (H y), windowFT, ← integral_mul_const]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun x => ?_
    simp only [F, e]
    rw [add_sub_cancel_right, add_sub_assoc, Complex.ofReal_add, mul_add, Complex.exp_add]
    push_cast
    ring_nf
  change (∫ x : ℝ, (thickQuadTomogram B W g x r : ℂ) * e x) =
    windowFT g (-1) * (((1 / (2 * Real.pi) ^ N : ℝ) : ℂ) * ∫ y : E, (W y : ℂ) * e (H y))
  simp_rw [houter]
  rw [integral_const_mul, integral_integral_swap hint]
  simp_rw [hinner, integral_const_mul]
  ring

/-- The Wigner-coordinate reconstruction step in Eqs. (27)–(28) for a symmetric
nonsingular quadratic form, with zero linear part. The assumptions make Fourier
inversion pointwise. There is no regularization parameter in the result. -/
private lemma pure_quadratic
    (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (hB : B.IsSymm) (hd : B.det ≠ 0)
    (W : E → ℝ) (hw : Continuous W) (hi : Integrable W)
    (hf : Integrable (𝓕 (fun y : E => (W y : ℂ) *
      Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct y (B.mulVec y) : ℝ) : ℂ)))))
    (q : E) :
    ((|B.det| : ℝ) : ℂ) / (((2 * Real.pi) ^ N : ℝ) : ℂ) *
      (∫ r : E, sharpQuadPair B W r
        (fun x => Complex.exp (Complex.I * ((x - quadEnergy B r q : ℝ) : ℂ)))) = (W q : ℂ) := by
  have h := gaussian_window_and_coherent_tomogram_eq60_66.1 1 one_pos
  have hn : windowFT (gaussWindow 1) (-1) ≠ 0 := by
    rw [h.2.2.2.1]
    exact Complex.exp_ne_zero _
  have hthick := thick_quadratic_and_symplectic_inversion_eq59_72_77.1 B hB hd
    (gaussWindow 1) (integrable_of_integral_eq_one h.2.1) hn W hw hi hf q
  simp_rw [gaussian_slice B W hw hi, integral_const_mul] at hthick
  rw [div_mul_eq_div_div, ← mul_assoc, div_mul_cancel₀ _ hn] at hthick
  exact hthick

/-- The c-number energy in (26)–(27), including the linear term. -/
public noncomputable def energy (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (C r y : E) : ℝ := quadEnergy B r y + dotProduct (fun i => y i - r i) C

/-- Evaluation of the tomogram (27) against a function of the energy. -/
public noncomputable def sharpPair
    (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ) (C : E) (W : E → ℝ)
    (r : E) (φ : ℝ → ℂ) : ℂ :=
  (1 / ((2 * Real.pi) ^ N : ℝ) : ℝ) * ∫ y : E, (W y : ℂ) * φ (energy B C r y)

private lemma translated (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (hB : B.IsSymm) (C z : E) (hz : B.mulVec z = C.ofLp) (r y : E) :
    quadEnergy B (r - z) y = energy B C r y + (1 / 2 : ℝ) * dotProduct z C := by
  let a := fun i => y i - r i
  have hs : dotProduct z (B.mulVec a) = dotProduct a (B.mulVec z) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have he := congrFun (congrFun hB.eq i) j
    simp only [Matrix.transpose_apply] at he
    rw [he]
    ring
  have hadd : (fun i => y i - (r - z) i) = a + z.ofLp := by
    ext i
    simp [a, sub_eq_add_neg, add_assoc]
    exact add_comm _ _
  unfold energy quadEnergy
  rw [hadd, Matrix.mulVec_add, add_dotProduct, dotProduct_add, dotProduct_add, hs, hz]
  unfold a
  ring

/-- Inverting (27) by the classical inversion (22) invoked immediately before
(28). This recovers W in phase space. Replacing the phase by an operator
exponential is a separate assertion. -/
public theorem sharp_quadric_wigner_inversion_eq27_28
    (B : Matrix (Fin (2 * N)) (Fin (2 * N)) ℝ)
    (hB : B.IsSymm) (hd : B.det ≠ 0) (C : E)
    (W : E → ℝ) (hw : Continuous W) (hi : Integrable W)
    (hf : Integrable (𝓕 (fun y : E => (W y : ℂ) *
      Complex.exp (Complex.I * (((1 / 2 : ℝ) * dotProduct y (B.mulVec y) : ℝ) : ℂ)))))
    (q : E) :
    ((|B.det| : ℝ) : ℂ) / (((2 * Real.pi) ^ N : ℝ) : ℂ) *
      (∫ r : E, sharpPair B C W r
        (fun x => Complex.exp (Complex.I * ((x - energy B C r q : ℝ) : ℂ)))) = (W q : ℂ) := by
  let z : E := WithLp.toLp 2 (B⁻¹.mulVec C)
  have hz : B.mulVec z = C.ofLp := by
    change B.mulVec (B⁻¹.mulVec C) = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B (isUnit_iff_ne_zero.mpr hd),
      Matrix.one_mulVec]
  let F := fun r : E => sharpQuadPair B W r
    (fun x => Complex.exp (Complex.I * ((x - quadEnergy B r q : ℝ) : ℂ)))
  have he (r : E) : sharpPair B C W r
      (fun x => Complex.exp (Complex.I * ((x - energy B C r q : ℝ) : ℂ))) = F (r - z) := by
    simp only [F, sharpPair, sharpQuadPair, translated B hB C z hz, add_sub_add_right_eq_sub]
  simp_rw [he]
  rw [integral_sub_right_eq_self F z]
  exact pure_quadratic B hB hd W hw hi hf q

end QatlibQuantumMeasurement.Papers.GenTomoMap12
