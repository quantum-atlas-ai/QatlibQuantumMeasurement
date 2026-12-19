module

public import QatlibQuantumMeasurement.Papers.BehavMLE16.MaximumLikelihood
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Truncated semicircle moments in Eqs. (9), (10), (14)

The authors adopt a continuous spectral density, with the noise
standard deviation as the unit. We integrate that density up to its
right endpoint. No finite-sample spectral law is assumed exact.
-/

open Real Set MeasureTheory

namespace QatlibQuantumMeasurement.Papers.BehavMLE16

noncomputable section

private def arcArea (R x : ℝ) :=
  (x * √(R^2-x^2) + R^2 * arcsin (x/R)) / 2

private def primitive (R a b c x : ℝ) :=
  (a * arcArea R x + b * (-(√(R^2-x^2))^3/3) +
    c * ((R^2 * arcArea R x - x * (√(R^2-x^2))^3)/4)) / (2*π)

private lemma primitive_deriv {R x : ℝ} (hr : 0 < R) (hx : x ∈ Ioo (-R) R)
    (a b c : ℝ) : HasDerivAt (primitive R a b c)
      ((a + b*x + c*x^2) * √(R^2-x^2)/(2*π)) x := by
  let s := √(R^2-x^2)
  have hh : 0 < R^2-x^2 := by nlinarith [mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2)]
  have hp : 0 < s := sqrt_pos.2 hh
  have hs : s^2 = R^2-x^2 := sq_sqrt hh.le
  have ds : HasDerivAt (fun t => √(R^2-t^2)) (-x/s) x := by
    have h := ((hasDerivAt_const x (R^2)).sub ((hasDerivAt_id' x).pow 2)).sqrt hh.ne'
    convert h using 1
    simp [s]
    ring
  have da : HasDerivAt (fun t => arcsin (t/R)) (1/s) x := by
    have h1 : -1 < x/R := by rw [lt_div_iff₀ hr];simpa using hx.1
    have h2 : x/R < 1 := by rw [div_lt_iff₀ hr];simpa using hx.2
    have h := (Real.hasDerivAt_arcsin h1.ne' h2.ne).comp x ((hasDerivAt_id' x).div_const R)
    convert! h using 1
    rw [show 1-(x/R)^2 = (R^2-x^2)/R^2 by field_simp, sqrt_div hh.le, sqrt_sq hr.le]
    field_simp
    rfl
  have dh : HasDerivAt (arcArea R) s x := by
    have h := (((hasDerivAt_id' x).mul ds).add (da.const_mul (R^2))).div_const 2
    convert! h using 1
    change s = (1*s+x*(-x/s)+R^2*(1/s))/2
    field_simp
    nlinarith
  have dt : HasDerivAt (fun t => (√(R^2-t^2))^3) (-3*x*s) x := by
    convert ds.pow 3 using 1
    change -3*x*s = (3:ℕ)*s^(3-1)*(-x/s)
    norm_num
    field_simp
  have di : HasDerivAt (fun t => (R^2 * arcArea R t - t * (√(R^2-t^2))^3)/4)
      (x^2*s) x := by
    convert ((dh.const_mul (R^2)).sub ((hasDerivAt_id' x).mul dt)).div_const 4 using 1
    change x^2*s = (R^2*s-(1*s^3+x*(-3*x*s)))/4
    linear_combination s/4 * hs
  convert! (((dh.const_mul a).add ((dt.neg.div_const 3).const_mul b)).add
    (di.const_mul c)).div_const (2*π) using 1
  unfold s
  ring

private theorem integrated {R q : ℝ} (hr : 0 < R) (hq : -R ≤ q) (hq' : q ≤ R)
    (a b c : ℝ) :
    (∫ x in q..R, (a + b*x + c*x^2) * √(R^2-x^2)/(2*π)) =
      primitive R a b c R - primitive R a b c q := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hq' ?_
    (fun _ hx => primitive_deriv hr ⟨hq.trans_lt hx.1,hx.2⟩ a b c) ?_
  · unfold primitive arcArea
    exact Continuous.continuousOn (by fun_prop)
  · exact Continuous.intervalIntegrable (by fun_prop) _ _

/-- Eq. (14), first shifted tail of the semicircle in units ε=1. -/
public theorem trace_tail_eq14 (N q : ℝ) (hN : 0 < N)
    (hq : 0 ≤ q) (hu : q ≤ 2*√N) :
    (∫ x in q..2*√N, (x-q) * √(4*N-x^2)/(2*π)) =
      ((q^2+8*N)*√(4*N-q^2)-12*q*N*(π/2-arcsin (q/(2*√N))))/(12*π) := by
  have hp : 0 < 2*√N := by positivity
  have hs : (2*√N)^2 = 4*N := by rw [mul_pow, sq_sqrt hN.le];ring
  have h := integrated hp (by linarith : -(2*√N) ≤ q) hu (-q) 1 0
  simp only [primitive,arcArea,hs, sub_self,sqrt_zero,div_self hp.ne',arcsin_one,
    one_mul,zero_mul,add_zero,show ∀ x : ℝ, -q+x=x-q by intro;ring] at h
  have hh : (√(4*N-q^2))^3 = (4*N-q^2)*√(4*N-q^2) := by
    rw [pow_succ, sq_sqrt (by nlinarith)]
  rw [h,hh]
  ring

/-- Eq. (9), second shifted tail. -/
public theorem kite_tail_eq9 (N q : ℝ) (hN : 0 < N)
    (hq : 0 ≤ q) (hu : q ≤ 2*√N) :
    (∫ x in q..2*√N, (x-q)^2 * √(4*N-x^2)/(2*π)) =
      N*(N+q^2)/π * (π/2-arcsin (q/(2*√N))) -
      q*(q^2+26*N)/(24*π)*√(4*N-q^2) := by
  have hp : 0 < 2*√N := by positivity
  have hs : (2*√N)^2 = 4*N := by rw [mul_pow, sq_sqrt hN.le];ring
  have h := integrated hp (by linarith : -(2*√N) ≤ q) hu (q^2) (-2*q) 1
  simp only [primitive,arcArea,hs,sub_self,sqrt_zero,div_self hp.ne',arcsin_one,one_mul,
    show ∀ x : ℝ, q^2 + -2*q*x+x^2 = (x-q)^2 by intro;ring] at h
  have hh : (√(4*N-q^2))^3 = (4*N-q^2)*√(4*N-q^2) := by
    rw [pow_succ, sq_sqrt (by nlinarith)]
  rw [h, hh]
  ring

/-- Formula (10) from the L contribution, the support diagonal
contribution and the continuum kernel integral. -/
public theorem penalty_eq10 (r d : ℕ) (hr : r < d) (q : ℝ)
    (hq : 0 ≤ q) (hu : q ≤ 2*√(kernelDim r d)) :
    let N := kernelDim r d
    expectedL r d + (r:ℝ) * (1+q^2) +
      (∫ x in q..2*√N, (x-q)^2 * √(4*N-x^2)/(2*π)) =
      expectedLambda r d q (π/2-arcsin (q/(2*√N))) := by
  intro N
  have hn : 0 < N := sub_pos.mpr (by exact_mod_cast hr)
  rw [kite_tail_eq9 N q hn hq hu]
  unfold expectedLambda expectedKite N
  ring

end
end QatlibQuantumMeasurement.Papers.BehavMLE16
