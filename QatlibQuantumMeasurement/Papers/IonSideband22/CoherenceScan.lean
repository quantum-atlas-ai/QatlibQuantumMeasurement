module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase scan of the three one-phonon levels

The supplement of arXiv:2205.11444v1, pp. 9–10, specifies the support
and two consecutive pulse areas. For each pulse only the down vacuum
and the up state with one excitation in the addressed mode are coupled.
The expression (15) can exceed one even before a choice of phase
conventions for the laboratory pulse sequence.
-/

open Complex
open scoped Real

namespace QatlibQuantumMeasurement.Papers.IonSideband22

/-- Coordinates after the carrier flip. The first coordinate is the
down vacuum. The other three have spin up and one occupied mode. -/
public abbrev ScanState := ℂ × (Fin 3 → ℂ)

/-- The blue-sideband rotation restricted to the active two-level pair.
The pulse area is twice the angle in the transition amplitudes. -/
@[expose] public noncomputable def scanPulse (i : Fin 3) (θ : ℝ) (z : ℂ) (x : ScanState) :
    ScanState :=
  (Real.cos (θ/2) * x.1 - star z * Real.sin (θ/2) * x.2 i,
   Function.update x.2 i (z * Real.sin (θ/2) * x.1 + Real.cos (θ/2) * x.2 i))

/-- The pulse pair in the supplement gives an equal-weight sum of
the two addressed amplitudes, retaining both complex phases. -/
public theorem scan_amplitude (i j : Fin 3) (hij : i ≠ j) (z w : ℂ) (x : Fin 3 → ℂ) :
    (scanPulse j (π/2) w (scanPulse i π z (0,x))).1 =
      -((Real.sqrt 2 : ℂ)/2) * (star z * x i + star w * x j) := by
  simp only [scanPulse, Function.update_of_ne hij.symm, Real.sin_pi_div_two,
    Real.cos_pi_div_two, show π/2/2 = π/4 by ring, Real.cos_pi_div_four,
    Real.sin_pi_div_four, ofReal_zero, ofReal_one, ofReal_div, ofReal_ofNat]
  ring

/-- The corrected probability for pure inputs under (3), making the
interference term and the two half-populations explicit. -/
public theorem corrected_scan_probability (i j : Fin 3) (hij : i ≠ j) (z w : ℂ)
    (hz : ‖z‖ = 1) (hw : ‖w‖ = 1) (x : Fin 3 → ℂ) :
    ‖(scanPulse j (π/2) w (scanPulse i π z (0,x))).1‖^2 =
      (‖x i‖^2 + ‖x j‖^2)/2 + (star z * w * (x i * star (x j))).re := by
  rw [scan_amplitude i j hij, norm_mul, norm_neg, norm_div, Complex.norm_real,
    Complex.norm_ofNat, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, div_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have h (a b : ℂ) : ‖a+b‖^2 = ‖a‖^2 + ‖b‖^2 + 2 * (a * star b).re := by
    simp only [Complex.sq_norm, Complex.normSq_apply, add_re, add_im, mul_re, star_def,
      conj_re, conj_im]
    ring
  rw [h, norm_mul, norm_mul, norm_star, norm_star, hz, hw, star_mul, star_star,
    show star z * x i * (star (x j) * w) = star z * w * (x i * star (x j)) by ring]
  ring

/-- With all population in an equal superposition of the first two
listed one-phonon levels, (15) evaluates to 3/2 at zero phase. -/
public theorem erratum_e002_probability :
    ∃ x : Fin 3 → ℂ, (∑ i, ‖x i‖^2) = 1 ∧
      let printed := ‖x 0‖^2 + ‖x 1‖^2 + ‖x 0 * star (x 1)‖ * Real.cos (0+0)
      printed = 3/2 ∧ 1 < printed ∧
        ‖(scanPulse 1 (π/2) 1 (scanPulse 0 π 1 (0,x))).1‖^2 = 1 := by
  let r : ℂ := (Real.sqrt 2 : ℂ)/2
  have hr : ‖r‖^2 = 1/2 := by
    rw [show r = _ from rfl, norm_div, Complex.norm_real, Real.norm_eq_abs, div_pow, sq_abs,
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Complex.norm_ofNat]
    norm_num
  let x : Fin 3 → ℂ := ![r,r,0]
  refine ⟨x,?_,?_⟩
  · simp [Fin.sum_univ_three, x, hr]
    norm_num
  intro p
  have hp : p = 3/2 := by
    simp only [p,x,Matrix.cons_val_zero,Matrix.cons_val_one,norm_mul,norm_star,← sq,
      hr, zero_add, Real.cos_zero]
    norm_num
  refine ⟨hp,by rw [hp]; norm_num,?_⟩
  rw [corrected_scan_probability 0 1 (by decide) 1 1 (norm_one) (norm_one)]
  have hre : (r * star r).re = 1/2 := by
    rw [star_def, mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re, hr]
  simp only [x, Matrix.cons_val_zero, Matrix.cons_val_one, hr, star_one, one_mul, hre]
  norm_num

end QatlibQuantumMeasurement.Papers.IonSideband22
