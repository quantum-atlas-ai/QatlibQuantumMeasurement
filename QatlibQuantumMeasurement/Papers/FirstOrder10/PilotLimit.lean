module

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The scalar two-stage limit with a random threshold

Section 3.4 compares conditional CDFs to the normal law. The
Berry–Esseen estimate is an input. The scale and bias at a pilot
outcome give the conditional threshold scale*y − bias. Its limit
depends on whether the number of blocks or copies was used.
-/

open Real MeasureTheory ProbabilityTheory Filter Topology

namespace QatlibQuantumMeasurement.Papers.FirstOrder10

noncomputable section

/-- Standard normal cumulative distribution function. -/
@[expose] public def normal (x : ℝ) := (gaussianReal 0 1).real (Set.Iic x)

private lemma normal_bound {x y : ℝ} (h : x ≤ y) :
    normal y - normal x ≤ (√(2*π))⁻¹ * (y-x) := by
  have hi : Set.Iic y \ Set.Iic x = Set.Ioc x y := by ext; simp
  unfold normal
  rw [← measureReal_sdiff (Set.Iic_subset_Iic.mpr h) measurableSet_Iic,hi,measureReal_def,
    gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]
  calc
    _ ≤ ∫ _ in Set.Ioc x y, (√(2*π))⁻¹ := by
      apply setIntegral_mono_on (integrable_gaussianPDFReal _ _).integrableOn
        (integrableOn_const (by simp)) measurableSet_Ioc
      intro t _
      simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
      exact mul_le_of_le_one_right (by positivity)
        (exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simpa using sq_nonneg t) (by norm_num)))
    _ = _ := by rw [setIntegral_const,Real.volume_real_Ioc_of_le h,smul_eq_mul,mul_comm]

private lemma normal_lip (x y : ℝ) :
    |normal x - normal y| ≤ (√(2*π))⁻¹ * |x-y| := by
  have hm : Monotone normal := fun _ _ h => measureReal_mono (Set.Iic_subset_Iic.mpr h)
  rcases le_total x y with h|h
  · rw [abs_sub_comm,abs_sub_comm x,abs_of_nonneg (sub_nonneg.mpr (hm h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact normal_bound h
  · rw [abs_of_nonneg (sub_nonneg.mpr (hm h)),abs_of_nonneg (sub_nonneg.mpr h)]
    exact normal_bound h

/-- Mixture convergence for finite pilot data, including the case
of unit limiting threshold scale. The input errors may depend on the pilot. -/
public theorem pilot_limit {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (q : ∀ n, Ω n → ℝ) (hp : ∀ n i, 0 ≤ q n i) (ht : ∀ n, ∑ i, q n i = 1)
    (F : ∀ n, Ω n → ℝ → ℝ) (e scale bias : ∀ n, Ω n → ℝ) (a : ℝ)
    (hbe : ∀ n i x, |F n i x - normal x| ≤ e n i)
    (he : Tendsto (fun n => ∑ i, q n i * e n i) atTop (𝓝 0))
    (hs : Tendsto (fun n => ∑ i, q n i * |scale n i - a|) atTop (𝓝 0))
    (hb : Tendsto (fun n => ∑ i, q n i * |bias n i|) atTop (𝓝 0)) (y : ℝ) :
    Tendsto (fun n => ∑ i, q n i * F n i (scale n i * y - bias n i)) atTop
      (𝓝 (normal (a*y))) := by
  let L := (√(2*π))⁻¹
  have hw := he.add (((hs.mul_const |y|).add hb).const_mul L)
  simp only [zero_mul,zero_add,mul_zero] at hw
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hw
  rw [Real.dist_eq]
  have hq : normal (a*y) = ∑ i, q n i * normal (a*y) := by
    rw [← Finset.sum_mul,ht,one_mul]
  rw [hq,← Finset.sum_sub_distrib,Finset.sum_mul,← Finset.sum_add_distrib,
    Finset.mul_sum,← Finset.sum_add_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  let t := scale n i * y - bias n i
  have heq : |t-a*y| ≤ |scale n i-a| * |y| + |bias n i| := by
    rw [show t-a*y=(scale n i-a)*y-bias n i by unfold t;ring,← abs_mul]
    exact abs_sub _ _
  rw [← mul_sub,abs_mul,abs_of_nonneg (hp n i)]
  have hh := (abs_sub_le (F n i t) (normal t) (normal (a*y))).trans
    (add_le_add (hbe n i t) ((normal_lip t (a*y)).trans
      (mul_le_mul_of_nonneg_left heq (by positivity))))
  refine (mul_le_mul_of_nonneg_left hh (hp n i)).trans ?_
  unfold L
  exact le_of_eq (by ring)

/-- Lemmas 2 and 4, componentwise for a continuous outcome likelihood
on a dominating measure. The envelope controls the derivative of the
outcome density before multiplication by the statistic. -/
public theorem moment_derivative {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (p dp : ℝ → Ω → ℝ) (T bound : Ω → ℝ) (t : ℝ) (s : Set ℝ) (hs : s ∈ 𝓝 t)
    (hm : ∀ᶠ x in 𝓝 t, AEStronglyMeasurable (fun w => T w * p x w) μ)
    (ht : Integrable (fun w => T w * p t w) μ)
    (hd : AEStronglyMeasurable (fun w => T w * dp t w) μ)
    (he : Integrable (fun w => |T w| * bound w) μ)
    (hp : ∀ᵐ w ∂μ, ∀ x ∈ s, HasDerivAt (fun y => p y w) (dp x w) x ∧ |dp x w| ≤ bound w) :
    HasDerivAt (fun x => ∫ w, T w * p x w ∂μ) (∫ w, T w * dp t w ∂μ) t := by
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun x w => T w * p x w) (F':=fun x w => T w * dp x w)
    hs hm ht hd ?_ he ?_).2
  · filter_upwards [hp] with w hw x hx
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_mul_of_nonneg_left (hw x hx).2 (abs_nonneg _)
  · filter_upwards [hp] with w hw x hx
    exact (hw x hx).1.const_mul (T w)

end
end QatlibQuantumMeasurement.Papers.FirstOrder10
