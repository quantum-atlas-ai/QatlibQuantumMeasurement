module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Figure 2

The first population is t⁴ sin²(1/t). Its second derivative exists
at zero but is discontinuous there. We test the displayed information
on a sequence of zeros of the sine, using the prescribed extension
at the origin.
-/

open Filter Topology Real

namespace QatlibQuantumMeasurement.Papers.BuresRank16.Oscillations

noncomputable section

@[expose] public def amp (t : ℝ) := t^2 * sin t⁻¹
@[expose] public def prob (t : ℝ) := amp t ^ 2
@[expose] public def velocity (t : ℝ) := 2*t*sin t⁻¹ - cos t⁻¹
@[expose] public def curve (t : ℝ) := if t = 0 then 0 else 4*velocity t^2/(1-prob t)

private lemma smooth_away {t : ℝ} (h : t ≠ 0) : HasDerivAt amp (velocity t) t := by
  have hh := ((hasDerivAt_id' t).pow 2).mul ((hasDerivAt_id' t).inv h).sin
  convert hh using 1
  · rfl
  simp [velocity]
  field_simp
  ring

private lemma small_amp (t : ℝ) : |t⁻¹*amp t| ≤ |t| := by
  by_cases hz : t = 0
  · simp [hz]
  have he : t⁻¹*amp t = t*sin t⁻¹ := by unfold amp;field_simp
  rw [he,abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)

private lemma at_zero : HasDerivAt amp 0 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (continuous_abs.tendsto (0:ℝ)).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) he
  simpa [amp,Real.norm_eq_abs] using small_amp t

private lemma slope (t : ℝ) : HasDerivAt prob (2*amp t*velocity t) t := by
  by_cases h : t = 0
  · subst t
    simpa [amp,prob] using! at_zero.pow 2
  simpa [prob] using! (smooth_away h).pow 2

private lemma derivative : deriv prob = fun t => 2*amp t*velocity t :=
  funext fun t => (slope t).deriv

private lemma twice_zero : HasDerivAt (deriv prob) 0 0 := by
  rw [derivative,hasDerivAt_iff_tendsto_slope_zero,tendsto_zero_iff_norm_tendsto_zero]
  have he : Tendsto (fun t : ℝ => 2*|t| *(2*|t|+1)) (𝓝[≠] 0) (𝓝 0) := by
    have ht : Continuous (fun t : ℝ => 2*|t| *(2*|t|+1)) := by fun_prop
    simpa using (ht.tendsto 0).mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
  refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) he
  have hh : |velocity t| ≤ 2*|t|+1 := by
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact add_le_add (mul_le_of_le_one_right (by positivity) (abs_sin_le_one _)) (abs_cos_le_one _)
  have hz : amp 0 = 0 := by simp [amp]
  simp only [zero_add,hz,mul_zero,zero_mul,sub_zero,smul_eq_mul,Real.norm_eq_abs]
  rw [show t⁻¹*(2*amp t*velocity t)=2*(t⁻¹*amp t)*velocity t by ring,abs_mul,
    abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left (small_amp t) (by norm_num)) hh (abs_nonneg _) (by positivity)

private def point (n : ℕ) := ((n:ℝ)*(2*π))⁻¹

private lemma point_limit : Tendsto point atTop (𝓝 0) :=
  tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_mul_const (by positivity))

private lemma at_point (n : ℕ) (hn : 0 < n) :
    deriv (deriv prob) (point n) = 2 ∧ curve (point n) = 4 := by
  have hx : point n ≠ 0 := by unfold point; positivity
  have hs : sin (n*(2*π)) = 0 := by simpa using sin_add_nat_mul_two_pi 0 n
  have ha : amp (point n) = 0 := by simp [amp,point,hs]
  have hv : velocity (point n) = -1 := by
    simp [velocity,point,hs,cos_nat_mul_two_pi]
  have hd : DifferentiableAt ℝ velocity (point n) := by unfold velocity; fun_prop
  constructor
  · rw [derivative]
    simpa [Pi.mul_def,ha,hv] using ((((smooth_away hx).const_mul 2).mul hd.hasDerivAt).deriv)
  · norm_num [curve,prob,hx,ha,hv]

/-- Both discontinuities claimed in the caption, with an explicit
sequence converging to the base point. -/
public theorem discontinuous :
    HasDerivAt (deriv prob) 0 0 ∧ ¬ ContinuousAt (deriv (deriv prob)) 0 ∧
      ¬ ContinuousAt curve 0 := by
  have he : ∀ᶠ n in atTop, deriv (deriv prob) (point n) = 2 ∧ curve (point n) = 4 :=
    (eventually_gt_atTop 0).mono at_point
  refine ⟨twice_zero,fun hc => ?_,fun hc => ?_⟩
  · have hh := tendsto_nhds_unique (hc.tendsto.comp point_limit)
      ((tendsto_const_nhds (x:=(2:ℝ))).congr' (he.mono fun _ h => h.1.symm))
    norm_num [twice_zero.deriv] at hh
  · have hh := tendsto_nhds_unique (hc.tendsto.comp point_limit)
      ((tendsto_const_nhds (x:=(4:ℝ))).congr' (he.mono fun _ h => h.2.symm))
    norm_num [curve] at hh

end
end QatlibQuantumMeasurement.Papers.BuresRank16.Oscillations
