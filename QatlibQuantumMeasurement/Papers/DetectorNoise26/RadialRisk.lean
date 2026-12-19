module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Radial infidelity in Appendix A

We use the coaxial specialization of (A2) directly. The mixed
second-order coefficient in (A6) and the two orders of decay in
(A9) can be checked separately, without differentiating a square
root at the pure boundary.
-/

open Filter Topology

namespace QatlibQuantumMeasurement.Papers.DetectorNoise26

@[expose] public noncomputable def loss (r t : ℝ) :=
  (1-r*t-Real.sqrt (1-r^2)*Real.sqrt (1-t^2))/2

private lemma scale_limit :
    Tendsto (fun n : ℕ => Real.sqrt n) atTop atTop :=
  Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop

private lemma product (t r : ℝ) (ht : t^2 < 1) (hr : r^2 < 1) :
    loss r t * (2*(1-r*t+Real.sqrt (1-r^2)*Real.sqrt (1-t^2))) = (r-t)^2 := by
  have hs : (Real.sqrt (1-r^2)*Real.sqrt (1-t^2))^2 = (1-r^2)*(1-t^2) := by
    rw [mul_pow,Real.sq_sqrt (sub_nonneg.mpr hr.le),Real.sq_sqrt (sub_nonneg.mpr ht.le)]
  unfold loss
  linear_combination -hs

/-- The corrected second-order constant along the scaling in (A4). -/
public theorem mixed_limit (t a : ℝ) (ht : t^2 < 1) :
    Tendsto (fun n : ℕ => n * loss (t + a/Real.sqrt n) t) atTop
      (𝓝 (a^2/(4*(1-t^2)))) := by
  let r := fun n : ℕ => t + a/Real.sqrt n
  let D := fun x : ℝ => 2*(1-x*t+Real.sqrt (1-x^2)*Real.sqrt (1-t^2))
  have hd : D t = 4*(1-t^2) := by
    unfold D
    rw [Real.mul_self_sqrt (sub_nonneg.mpr ht.le)]
    ring
  have hz : 0 < D t := by rw [hd]; linarith
  have hc : Continuous D := by unfold D; fun_prop
  have hr : Tendsto r atTop (𝓝 t) := by
    simpa [r] using (tendsto_const_nhds (x:=t)).add
      ((tendsto_const_nhds (x:=a)).div_atTop scale_limit)
  have hd' := (hc.tendsto t).comp hr
  rw [← hd]
  apply ((tendsto_const_nhds (x:=a^2)).div hd' hz.ne').congr'
  filter_upwards [eventually_gt_atTop 0,hd'.eventually (lt_mem_nhds hz),
    (hr.pow 2).eventually (gt_mem_nhds ht)] with n hn he h
  change 0 < D (r n) at he
  change a^2/D (r n) = n * loss (r n) t
  rw [div_eq_iff he.ne',mul_assoc,show loss (r n) t * D (r n) = (r n - t)^2 from product t _ ht h]
  unfold r
  rw [add_sub_cancel_left,div_pow,Real.sq_sqrt (by positivity)]
  field_simp

/-- At t=3/5 the factor from (A6) predicts 5/16, whereas (A2)
gives 25/64. An O(δ³) remainder cannot account for this. -/
public theorem printed_limit_fails :
    ¬ Tendsto (fun n : ℕ => n * loss (3/5 + 1/Real.sqrt n) (3/5)) atTop
      (𝓝 (1/(4*Real.sqrt (1-(3/5:ℝ)^2)))) := by
  intro h
  have hh := tendsto_nhds_unique h (mixed_limit (3/5) 1 (by norm_num))
  rw [show 1-(3/5:ℝ)^2 = (4/5)^2 by norm_num,Real.sqrt_sq (by norm_num)] at hh
  norm_num at hh

/-- At a pure target, the linear loss in (A8) is exact. -/
public theorem pure_loss (ξ : ℝ) : loss (1-ξ) 1 = ξ/2 := by simp [loss]

/-- The second target may approach purity at any faster rate,
as in 1−t ≪ ξ preceding (A7). -/
public theorem boundary_limit (a : ℝ) (b : ℕ → ℝ) (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n : ℕ =>
      Real.sqrt n * loss (1-a/Real.sqrt n) (1-b n/Real.sqrt n)) atTop (𝓝 (a/2)) := by
  let F := fun p : ℝ × ℝ =>
    (a+p.1-a*p.1*p.2-Real.sqrt (a*(2-a*p.2))*Real.sqrt (p.1*(2-p.1*p.2)))/2
  have hf : Continuous F := by unfold F; fun_prop
  have ht := (hf.tendsto (0,0)).comp (hb.prodMk_nhds scale_limit.inv_tendsto_atTop)
  rw [show F (0,0) = a/2 by simp [F]] at ht
  apply ht.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  let s := Real.sqrt n
  have hs : 0 < s := by unfold s; positivity
  have he (z : ℝ) :
      Real.sqrt (z*(2-z*s⁻¹)) = Real.sqrt s * Real.sqrt (1-(1-z/s)^2) := by
    rw [← Real.sqrt_mul hs.le]
    congr 1
    field_simp
    ring
  change (a+b n-a*b n*s⁻¹-Real.sqrt (a*(2-a*s⁻¹))*Real.sqrt (b n*(2-b n*s⁻¹)))/2 =
    s * loss (1-a/s) (1-b n/s)
  rw [he,he,mul_mul_mul_comm (Real.sqrt s),Real.mul_self_sqrt hs.le]
  unfold loss
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.DetectorNoise26
