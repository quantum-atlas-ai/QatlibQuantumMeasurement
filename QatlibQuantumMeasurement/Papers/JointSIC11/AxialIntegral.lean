module

public import Mathlib.Analysis.SpecialFunctions.Artanh
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The axial mean errors of Eq. (36), arXiv:1105.4561v1

Starting with the angular integral on page 8, put σ₁=σ₂=a and
σ₃=b. Its denominator reduces to a positive quadratic squared.
We evaluate both nonsingular anisotropic branches.
-/

open Real Set MeasureTheory

namespace QatlibQuantumMeasurement.Papers.JointSIC11

/-- Factor following the radial integration on p. 8 for equal transverse
variances. The power g^(3/2) is written as the cube of its square root. -/
@[expose] public noncomputable def axial (a b t : ℝ) : ℝ :=
  let g := b^2*(1-t^2)^2 + a^2*a^2/b^2*t^4 + (a^2+a^2)*t^2*(1-t^2)
  (a^2*b^2 + a^2*b^2 + (2*a^2*a^2 - a^2*b^2 - a^2*b^2)*t^2) / (Real.sqrt g)^3

private noncomputable def q (a b t : ℝ) := b^2 + (a^2-b^2)*t^2

private theorem qpos {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    0 < q a b t := by
  unfold q
  have h := pow_le_one₀ ht.1 ht.2 (n := 2)
  rcases h.eq_or_lt with e|e
  · rw [e]; nlinarith
  · nlinarith [mul_pos (sq_pos_of_pos hb) (sub_pos.mpr e),mul_nonneg (sq_nonneg a) (sq_nonneg t)]

private theorem reduce_axial {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : t ∈ Icc 0 1) :
    axial a b t = 2*a^2*b^3 / q a b t ^ 2 := by
  have hq := qpos ha hb ht
  have he : b^2*(1-t^2)^2 + a^2*a^2/b^2*t^4 + (a^2+a^2)*t^2*(1-t^2) =
      (q a b t / b)^2 := by unfold q; field_simp; ring
  unfold axial
  dsimp only
  rw [he,Real.sqrt_sq (by positivity)]
  field_simp
  unfold q
  ring

private theorem integrate_aux {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (H : ℝ → ℝ) (h0 : H 0 = 0)
    (h : ∀ t ∈ Icc (0 : ℝ) 1, HasDerivAt H (b / q a b t) t) :
    (∫ t in (0:ℝ)..1, axial a b t) = b + a^2 * H 1 := by
  let g (t : ℝ) := 2*a^2*b^3/q a b t ^ 2
  let F (t : ℝ) := a^2*b*t / q a b t + a^2 * H t
  have hder (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt F (g t) t := by
    have hn := qpos ha hb ht
    have hq : HasDerivAt (q a b) ((a^2-b^2)*(2*t)) t := by
      unfold q
      apply HasDerivAt.const_add
      simpa using ((hasDerivAt_id' t).pow 2).const_mul (a^2-b^2)
    have he := ((((hasDerivAt_id' t).const_mul (a^2*b)).div hq hn.ne').add
      ((h t ht).const_mul (a^2)))
    convert he using 1
    unfold g
    field_simp
    unfold q
    ring
  have hi : IntervalIntegrable g volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le zero_le_one]
    exact continuousOn_const.div (by unfold q; fun_prop) fun t ht => pow_ne_zero _ (qpos ha hb ht).ne'
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (f := F)
    (f' := g) (fun t ht => hder _ (by rwa [uIcc_of_le zero_le_one] at ht)) hi
  calc
    _ = ∫ t in (0:ℝ)..1, g t := by
      apply intervalIntegral.integral_congr
      intro t ht
      exact reduce_axial ha hb (by rwa [uIcc_of_le zero_le_one] at ht)
    _ = _ := by
      rw [he]
      simp [F,h0,q]
      field_simp

/-- The arctangent branch for σ₁=σ₂>σ₃>0. -/
public theorem oblate_eq36 {a b : ℝ} (hb : 0 < b) (h : b < a) :
    let c := Real.sqrt (a^2-b^2)
    Real.sqrt (2/Real.pi) * (∫ t in (0:ℝ)..1, axial a b t) =
      Real.sqrt (2/Real.pi) * (a^2 * Real.arctan (c/b) / c + b) := by
  intro c
  have ha := hb.trans h
  have hh : 0 < a^2-b^2 := by nlinarith
  have hc : 0 < c := Real.sqrt_pos.mpr hh
  have he : c^2 = a^2-b^2 := Real.sq_sqrt hh.le
  let H (t : ℝ) := Real.arctan (c*t/b) / c
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (b / q a b t) t := by
    have hp := qpos ha hb ht
    have hr := ((((hasDerivAt_id' t).const_mul c).div_const b).arctan).div_const c
    convert hr using 1
    field_simp
    unfold q
    rw [← he]
  rw [integrate_aux ha hb H (by simp [H]) hd]
  simp only [H,mul_one]
  ring

/-- The inverse hyperbolic tangent branch for σ₃>σ₁=σ₂>0. -/
public theorem prolate_eq36 {a b : ℝ} (ha : 0 < a) (h : a < b) :
    let c := Real.sqrt (b^2-a^2)
    Real.sqrt (2/Real.pi) * (∫ t in (0:ℝ)..1, axial a b t) =
      Real.sqrt (2/Real.pi) * (a^2 * Real.artanh (c/b) / c + b) := by
  intro c
  have hb := ha.trans h
  have hh : 0 < b^2-a^2 := by nlinarith
  have hc : 0 < c := Real.sqrt_pos.mpr hh
  have he : c^2 = b^2-a^2 := Real.sq_sqrt hh.le
  have lt : c < b := by nlinarith [sq_pos_of_pos ha]
  let H (t : ℝ) := Real.log ((b + c*t)/(b-c*t)) / (2*c)
  have hd (t) (ht : t ∈ Icc (0:ℝ) 1) : HasDerivAt H (b / q a b t) t := by
    have hp := qpos ha hb ht
    have h1 : 0 < b + c*t := by nlinarith [ht.1]
    have h2 : 0 < b - c*t := by nlinarith [ht.2]
    have hs := (hasDerivAt_id' t).const_mul c
    have hr := (((hs.const_add b).div ((hasDerivAt_const t b).sub hs) h2.ne').log
      (div_pos h1 h2).ne').div_const (2*c)
    convert hr using 1
    simp only [Pi.div_apply,Pi.sub_apply]
    rw [show q a b t = (b+c*t)*(b-c*t) by unfold q; linear_combination t^2 * he]
    field_simp
    ring
  rw [integrate_aux ha hb H (by simp [H,hb.ne']) hd]
  have hf : c/b ∈ Icc (-1:ℝ) 1 :=
    ⟨by linarith [div_pos hc hb], (div_le_one hb).mpr lt.le⟩
  rw [Real.artanh_eq_half_log hf, show (1 + c/b)/(1-c/b) = (b+c)/(b-c) by
    field_simp]
  simp only [H,mul_one]
  ring

end QatlibQuantumMeasurement.Papers.JointSIC11
