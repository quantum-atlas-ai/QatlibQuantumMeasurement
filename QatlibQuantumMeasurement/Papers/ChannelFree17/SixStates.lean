module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.SymmetricMoments
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The six-state identity in Example B

For a unit vector with entries a and b the six outcome probabilities
are the two populations and the four half-squared norms of a±b, a±ib.
Their third moment tests the complete three-copy operator by polarization.
-/

open Complex
open scoped InnerProductSpace ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

local notation "V" => EuclideanSpace ℂ (Fin 2)

/-- Computational, X and Y bases from Example B. -/
public noncomputable def sixVectors : Fin 6 → V := fun j =>
  let s := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  WithLp.toLp 2 (![![1,0],![0,1],![s,s],![s,-s],![s,I*s],![s,-I*s]] j)

private theorem balanced_cube (a b : ℂ) :
    (‖a‖^2)^3 + (‖b‖^2)^3 +
      (‖a+b‖^2/2)^3 + (‖a-b‖^2/2)^3 +
      (‖a-I*b‖^2/2)^3 + (‖a+I*b‖^2/2)^3 =
        3/2 * (‖a‖^2+‖b‖^2)^3 := by
  simp [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.mul_im]
  ring

/-- Eq. (15) as an operator identity on the full three-copy symmetric space. -/
public theorem six_three_copy : isCSS 3 (fun _ => 1/6) sixVectors := by
  rw [css_iff_diagonal]
  intro x hx
  let a := x 0
  let b := x 1
  let s := ((Real.sqrt 2 / 2 : ℝ) : ℂ)
  have hs : ‖s‖^2 = 1/2 := by
    rw [show s = ((Real.sqrt 2 / 2 : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hn : ‖a‖^2+‖b‖^2 = 1 := by
    have hh := EuclideanSpace.norm_sq_eq x
    rw [hx, one_pow, Fin.sum_univ_two] at hh
    exact hh.symm
  have hv : (fun j => ⟪sixVectors j, x⟫_ℂ) =
      ![a,b,(a+b)*s,(a-b)*s,(a-I*b)*s,(a+I*b)*s] := by
    funext j
    fin_cases j <;>
      simp [sixVectors, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply,
        a, b, s, -Complex.ofReal_div] <;> ring
  have h := balanced_cube a b
  rw [hn] at h
  change (∑ j : Fin 6, 1/6 * (‖(fun j => ⟪sixVectors j, x⟫_ℂ) j‖ ^ 2)^3) = _
  rw [show (fun j => 1/6 * (‖⟪sixVectors j, x⟫_ℂ‖^2)^3) =
    (fun j => 1/6 * (‖![a,b,(a+b)*s,(a-b)*s,(a-I*b)*s,(a+I*b)*s] j‖^2)^3) by
      funext j; rw [show ⟪sixVectors j,x⟫_ℂ = _ from congrFun hv j]]
  norm_num [Fin.sum_univ_six, mul_pow, hs, copyDim, Nat.choose]
  linarith only [h]

/-- For the correctly normalized matched POVM on two copies, the exact
fidelity at each pure input is three quarters. -/
public theorem six_universal_two (x : V) (hx : ‖x‖ = 1) :
    matchedFidelity 2 (fun _ => 1/6) sixVectors x = 3/4 := by
  have h := (universal_iff_css 2 _ _).mpr six_three_copy x hx
  norm_num at h
  exact h

end QatlibQuantumMeasurement.Papers.ChannelFree17
