module

public import QatlibQuantumMeasurement.Papers.AmplifiedPos18.ParametricGain
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.LinearCombination

/-!
# One-step variances and the printed strength threshold

The long-readout formulas (18) and (26) are the input here. We
rationalize before taking weak-probe limits, including the case of
blue detuning. The strength threshold in the text is tested separately.
-/

open Filter
open scoped Topology
namespace QatlibQuantumMeasurement.Papers.AmplifiedPos18
noncomputable section

/-- Equation (18) after the long-readout limit. -/
@[expose] public def zeroDetuned (χ γ n η μ : ℝ) :=
  1/2 + (γ-χ+Real.sqrt ((γ-χ)^2+8*μ*η*(γ+2*γ*n+2*μ)))/(8*μ*η)

/-- Equation (26), with Γ₋ from the line after (24). -/
@[expose] public def blueDetuned (χ γ n η μ : ℝ) :=
  1/2 + (γ-χ+μ*(η-1)+Real.sqrt ((γ-χ)^2+2*μ*χ*(1-η)+μ^2+
    2*γ*μ*(2*η*(n+1)-1)))/(2*η*μ)

private lemma rational {x t b : ℝ} (hx : 0<x) (ht : 0<t) (hb : 0 ≤ b) :
    (-x+Real.sqrt (x^2+t*b))/t = b/(x+Real.sqrt (x^2+t*b)) := by
  have hr : 0 ≤ x^2+t*b := by positivity
  have hs : 0<x+Real.sqrt (x^2+t*b) := by positivity
  field_simp
  nlinarith [Real.sq_sqrt hr]

/-- Equation (20) for (18) and the same weak-probe limit for (26).
Both equal the long-amplification variance of the two-step model. -/
public theorem weak_limit (χ γ n η : ℝ) (hx : γ<χ) (hg : 0 ≤ γ) (hn : 0 ≤ n)
    (he : 0<η) (he1 : η≤1) :
    Tendsto (zeroDetuned χ γ n η) (𝓝[>] 0) (𝓝 ((χ+2*γ*n)/(2*(χ-γ)))) ∧
    Tendsto (blueDetuned χ γ n η) (𝓝[>] 0) (𝓝 ((χ+2*γ*n)/(2*(χ-γ)))) := by
  let b := γ+2*γ*n
  have hb : 0 ≤ b := by unfold b;positivity
  have hv : 0 < χ-γ := sub_pos.mpr hx
  let R (x t y : ℝ) := 1/2+y/(x+Real.sqrt (x^2+t*y))
  have hr : R (χ-γ) 0 b = (χ+2*γ*n)/(2*(χ-γ)) := by
    simp only [R,b,zero_mul,add_zero,Real.sqrt_sq hv.le]
    have hh : χ-γ+(χ-γ) = 2*(χ-γ) := by ring
    rw [hh];field_simp;ring
  constructor
  · let f (u : ℝ) := R (χ-γ) (8*u*η) (b+2*u)
    have hf : ContinuousAt f 0 := by
      unfold f R
      fun_prop (disch := simp [Real.sqrt_sq hv.le];linarith)
    have hf0 : f 0 = (χ+2*γ*n)/(2*(χ-γ)) := by simpa [f] using hr
    rw [← hf0]
    apply hf.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0<u := hu
    have h := rational hv (show 0 < 8*u*η by positivity) (show 0 ≤ b+2*u by positivity)
    unfold f R zeroDetuned
    rw [← h,neg_sub,show (χ-γ)^2=(γ-χ)^2 by ring]
  · let f (u : ℝ) := R (χ-γ+u*(1-η)) (2*η*u) (b+(1-η/2)*u)
    have hf : ContinuousAt f 0 := by
      unfold f R
      fun_prop (disch := simp [Real.sqrt_sq hv.le];linarith)
    have hf0 : f 0 = (χ+2*γ*n)/(2*(χ-γ)) := by simpa [f] using hr
    rw [← hf0]
    apply hf.continuousWithinAt.tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with u hu
    have hu' : 0<u := hu
    have ht : 0 ≤ 1-η/2 := by linarith
    have he' : 0 ≤ 1-η := by linarith
    have h := rational (show 0<χ-γ+u*(1-η) by positivity) (show 0 < 2*η*u by positivity)
      (show 0 ≤ b+(1-η/2)*u by positivity)
    unfold f R blueDetuned
    rw [← h]
    unfold b
    ring_nf

/-- Equation (20) cannot be combined with the printed monotonicity
threshold on p. 20. Here increasing μ increases the variance strictly,
although χ is below that threshold. -/
public theorem threshold_fails :
    let χ := (3:ℝ)
    let γ := (1:ℝ)
    let n := (1:ℝ)
    let η := (1/4:ℝ)
    χ < 2*γ*(1+n)+γ*(Real.sqrt η-1) ∧
    (0:ℝ)<5/18 ∧ (5:ℝ)/18 < 30/19 ∧
    zeroDetuned χ γ n η (5/18) = 13/10 ∧
    zeroDetuned χ γ n η (30/19) = 7/5 ∧ (13:ℝ)/10<7/5 := by
  have h1 : Real.sqrt (1/4) = 1/2 := (Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)).mpr
    (by norm_num)
  have h2 : Real.sqrt (4+8*(5/18)*(1/4)*(1+2*1*1+2*(5/18))) = 22/9 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  have h3 : Real.sqrt (4+8*(30/19)*(1/4)*(1+2*1*1+2*(30/19))) = 92/19 := by
    rw [Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    norm_num
  norm_num at h1 h2 h3
  norm_num [zeroDetuned,h1,h2,h3]
/-- The thermal error in (11) is already present at zero duration.
This tests the printed value against the aligned noise model (8). -/
public theorem off_axis_zero (χ γ n η θ : ℝ) (hx : γ < χ) (hg : 0<γ) (hn : 0≤n)
    (he : 0<η) (ht : Real.sin (θ/2) ≠ 0) :
    let u := Real.cos (θ/2)^2
    let v := Real.sin (θ/2)^2
    let z := (χ-2*γ*n)/(2*(χ+γ)) + ((2-η)/(2*η) - γ*(1+2*n)/(2*(χ+γ)))
    estimateVariance χ γ n η 0 * u + z*v <
      estimateVariance χ γ n η 0 * u + estimateVariance (-χ) γ n η 0 * v := by
  intro u v z
  apply add_lt_add_right
  apply mul_lt_mul_of_pos_right _ (sq_pos_of_ne_zero ht)
  rw [estimateVariance_at_zero _ _ _ _ he.ne']
  have h : 0<χ+γ := by linarith
  have hf : 1/η-z=γ*(1+2*n)/(χ+γ) := by unfold z;field_simp;ring
  exact sub_pos.mp (hf.symm ▸ (by positivity : 0<γ*(1+2*n)/(χ+γ)))

private lemma identity (χ γ n h u : ℝ) (hg : 0≤γ) (hn : 0≤n) (hh : 0<h) (hu : 0<u) :
    let z := zeroDetuned χ γ n (h^2) u - 1/2
    0<z ∧ 8*u*h^2*z^2+2*(χ-γ)*z = γ+2*γ*n+2*u := by
  intro z
  let d := (γ-χ)^2+8*u*h^2*(γ+2*γ*n+2*u)
  have hd : 0<d := by unfold d;positivity
  have hs : Real.sqrt d ^ 2 = d := Real.sq_sqrt hd.le
  have hz : z=(γ-χ+Real.sqrt d)/(8*u*h^2) := by unfold z zeroDetuned d;ring
  rw [hz]
  have ht : (γ-χ)^2 < d := lt_add_of_pos_right _ (by positivity)
  constructor
  · exact div_pos (by nlinarith [Real.sqrt_pos.mpr hd]) (by positivity)
  · field_simp
    unfold d at hs
    nlinarith

/-- Separate correction of the monotonicity test for (18). Here h=√η. -/
public theorem corrected_threshold (χ γ n h u v : ℝ) (hg : 0≤γ) (hn : 0≤n)
    (hh : 0<h) (hu : 0<u) (hv : u<v) :
    (zeroDetuned χ γ n (h^2) u < zeroDetuned χ γ n (h^2) v ↔ γ+h*(γ+2*γ*n)<χ) ∧
    (zeroDetuned χ γ n (h^2) v < zeroDetuned χ γ n (h^2) u ↔ χ<γ+h*(γ+2*γ*n)) := by
  let x := zeroDetuned χ γ n (h^2) u-1/2
  let y := zeroDetuned χ γ n (h^2) v-1/2
  have hx : 0<x ∧ 8*u*h^2*x^2+2*(χ-γ)*x = γ+2*γ*n+2*u := identity _ _ _ _ _ hg hn hh hu
  have hy : 0<y ∧ 8*v*h^2*y^2+2*(χ-γ)*y = γ+2*γ*n+2*v := identity _ _ _ _ _ hg hn hh (hu.trans hv)
  have hx' := hx.1
  have hy' := hy.1
  have ha : 0 < 8*v*h^2*(x+y)+2*(χ-γ) := by
    apply pos_of_mul_pos_left _ hy'.le
    nlinarith [hy.2,show 0 < 8*v*h^2*x*y by have hv' := hu.trans hv;positivity,
      mul_nonneg hg hn]
  have hb : 0 < 2*x*(χ-γ)+4*u*h*x*(2*h*x+1) := by
    nlinarith [hx.2,show 0 < 4*u*h*x by positivity,mul_nonneg hg hn]
  have hd : (y-x)*(8*v*h^2*(x+y)+2*(χ-γ)) =
      2*(v-u)*(1-2*h*x)*(1+2*h*x) := by linear_combination hy.2 - hx.2
  have hi : (1-2*h*x)*(2*x*(χ-γ)+4*u*h*x*(2*h*x+1)) =
      2*x*(χ-γ-h*(γ+2*γ*n)) := by linear_combination (-2*h*x)*hx.2
  have ht : 0 < 2*(v-u)*(1+2*h*x) := by have := sub_pos.mpr hv;positivity
  have he : (y-x)*(8*v*h^2*(x+y)+2*(χ-γ))*(2*x*(χ-γ)+4*u*h*x*(2*h*x+1)) =
      2*(v-u)*(1+2*h*x)*(2*x)*(χ-γ-h*(γ+2*γ*n)) := by
    rw [hd]
    linear_combination (2*(v-u)*(1+2*h*x))*hi
  have hk : 0 < 2*(v-u)*(1+2*h*x)*(2*x) := mul_pos ht (by positivity)
  rw [mul_assoc (y-x)] at he
  have ha' := mul_pos ha hb
  constructor
  · rw [← sub_pos,← mul_pos_iff_of_pos_right ha']
    change 0 < (zeroDetuned χ γ n (h^2) v-zeroDetuned χ γ n (h^2) u)*_ ↔ _
    rw [show zeroDetuned χ γ n (h^2) v-zeroDetuned χ γ n (h^2) u=y-x by unfold x y;ring,
      he,mul_pos_iff_of_pos_left hk];constructor <;> intro h <;> linarith
  · rw [← sub_neg,← neg_pos,← mul_pos_iff_of_pos_right ha',neg_mul]
    rw [show zeroDetuned χ γ n (h^2) v-zeroDetuned χ γ n (h^2) u=y-x by unfold x y;ring,
      he,← mul_neg,mul_pos_iff_of_pos_left hk];constructor <;> intro h <;> linarith

end
end QatlibQuantumMeasurement.Papers.AmplifiedPos18
