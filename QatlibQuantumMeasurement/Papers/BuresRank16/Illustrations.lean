module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The two-parameter examples in (19)–(21) and (26)–(32)
-/

open Filter Topology Real

namespace QatlibQuantumMeasurement.Papers.BuresRank16

noncomputable section

/-- The two nonconstant-in-x populations in (19) have opposite
derivatives. The third derivative in this direction is zero. -/
@[expose] public def qutritInfo (x y : ℝ) :=
  (sin x * cos x)^2 / ((sin x^2 + sin y^2)/2) +
  (sin x * cos x)^2 / (cos x^2/2)

/-- Apply the Hessian correction (13) to the first two populations. -/
@[expose] public def qutritMetric (x y : ℝ) :=
  qutritInfo x y + 2*((if sin x^2 + sin y^2 = 0 then cos (2*x) else 0) +
    (if cos x^2 = 0 then -cos (2*x) else 0))

private lemma q_pos :
    ∀ᶠ x : ℝ in 𝓝[≠] 0, sin x ≠ 0 ∧ cos x ≠ 0 := by
  have hn := tendsto_sin_div_nhdsNE_zero.eventually_ne (by norm_num : (1:ℝ) ≠ 0)
  have hc : ∀ᶠ x : ℝ in 𝓝 0, cos x ≠ 0 :=
    continuous_cos.continuousAt.tendsto.eventually_ne (by norm_num)
  filter_upwards [hn,hc.filter_mono nhdsWithin_le_nhds] with x hx hh
  exact ⟨fun h => hx (by simp [h]),hh⟩

/-- Example 2. The coordinate of estimation is continuous for Hc
while the other coordinate gives a jump of −2. -/
public theorem qutrit_jump :
    qutritInfo 0 0 = 0 ∧ qutritMetric 0 0 = 2 ∧
    ContinuousAt (fun x => qutritMetric x 0) 0 ∧
    Tendsto (fun y => qutritMetric 0 y - qutritMetric 0 0) (𝓝[≠] 0) (𝓝 (-2)) := by
  have hz : qutritMetric 0 0 = 2 := by norm_num [qutritMetric,qutritInfo]
  refine ⟨by simp [qutritInfo],hz,continuousAt_iff_punctured_nhds.mpr ?_,?_⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [q_pos] with t ht
    rw [hz]
    simp [qutritMetric,qutritInfo,ht.1,ht.2]
    field_simp [ht.1,ht.2]
    nlinarith [sin_sq_add_cos_sq t]
  · apply tendsto_const_nhds.congr'
    filter_upwards [q_pos] with y hy
    rw [hz]
    norm_num [qutritMetric,qutritInfo,hy.1]

/-- The ray used in Example 3 has √ν=2ε. Along that ray the
exact formula (27) tends to the approximation in (32). -/
public theorem regulator_ray :
    Tendsto (fun t : ℝ => 4*(1-(2*t)^2)^2*sin (2*t)^2 /
      (1-(1-(2*t)^2)^2*cos (2*t)^2)) (𝓝[≠] 0) (𝓝 (4/3)) := by
  have he : Tendsto (fun t : ℝ => 2*t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using (show Continuous (fun t : ℝ => 2*t) by fun_prop).continuousAt.tendsto
        (x:=0) |>.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (by norm_num) hx
  let F := fun x : ℝ => (1-x^2)^2*(sin x/x)^2
  have hx : Tendsto (fun x : ℝ => x) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hf : Tendsto F (𝓝[≠] 0) (𝓝 1) := by
    simpa using (((hx.pow 2).const_sub 1).pow 2).mul (tendsto_sin_div_nhdsNE_zero.pow 2)
  have hr := (hf.const_mul 4).div (((hx.pow 2).const_sub 2).add hf) (by norm_num)
  norm_num only [zero_pow,OfNat.ofNat_ne_zero,not_false_eq_true,sub_zero,mul_one,
    show (2:ℝ)+1 = 3 by norm_num] at hr
  apply (hr.comp he).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  let x := 2*t
  have hn : x ≠ 0 := mul_ne_zero (by norm_num) ht
  have hd : 1-(1-x^2)^2*cos x^2 = (2-x^2+F x)*x^2 := by
    unfold F
    rw [show cos x ^ 2 = 1 - sin x ^ 2 by linarith [sin_sq_add_cos_sq x]]
    field_simp
    ring
  change 4*F x / (2-x^2+F x) = 4*(1-x^2)^2*sin x^2 / (1-(1-x^2)^2*cos x^2)
  rw [hd,show 4*(1-x^2)^2*sin x^2 = 4*F x*x^2 by unfold F;field_simp,
    mul_div_mul_right _ _ (pow_ne_zero _ hn)]

end
end QatlibQuantumMeasurement.Papers.BuresRank16
