module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Probability.Distributions.Gaussian.Real
public import QatlibQuantumMeasurement.Papers.AdaptiveQubit13.AdaptiveInfidelity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The normalization displayed in Section 3.4

At θ=0 take a binary qubit measurement with outcomes ±1. In each
two-copy block use the first copy only. The locally unbiased rule is
independent of the preliminary estimate, with block variance one.
Take k³ preliminary copies and k⁴ independent blocks in (10).
We test the claimed limit against the bounded continuous function
x ↦ exp(ix), by computing the expectation on the finite sample space.
-/

open Real Filter Topology ProbabilityTheory MeasureTheory

namespace QatlibQuantumMeasurement.Papers.FirstOrder10.Blocks

noncomputable section

open QatlibQuantumMeasurement.Papers.AdaptiveQubit13

@[expose] public def sign (b : Bool) : ℝ := if b then 1 else -1
@[expose] public def prob (θ : ℝ) (b : Bool) := (1 + θ * sign b)/2

/-- The characteristic function at frequency one of the k⁴ block
average scaled by the square root of the total number of copies. -/
@[expose] public def test (k : ℕ) :=
  ∑ w : Fin (k^4) → Bool, (∏ i, (prob 0 (w i):ℂ)) *
    Complex.exp (↑(√((k:ℝ)^3 + 2*k^4) * ((∑ i, sign (w i)) / (k:ℝ)^4)) * Complex.I)

private def x (k : ℕ) := √((k:ℝ)^3 + 2*k^4) / (k:ℝ)^4

private lemma char (k : ℕ) : test k = ↑((cos (x k))^(k^4)) := by
  let F := fun (_ : Fin (k^4)) (b : Bool) =>
    (prob 0 b:ℂ) * Complex.exp (↑(x k * sign b) * Complex.I)
  have hf (i) : ∑ b, F i b = ↑(cos (x k)) := by
    simp [F,sign,prob,Complex.exp_mul_I]
    ring
  calc
    _ = ∑ w : Fin (k^4) → Bool, ∏ i, F i (w i) := by
      refine Finset.sum_congr rfl fun w _ => ?_
      unfold F
      rw [Finset.prod_mul_distrib,← Complex.exp_sum,← Finset.sum_mul,← Complex.ofReal_sum,
        ← Finset.mul_sum]
      unfold x
      ring_nf
    _ = _ := by rw [← Fintype.prod_sum F];simp only [hf];simp

private lemma scale_sq :
    Tendsto (fun k : ℕ => (k:ℝ)^4 * x k ^ 2) atTop (𝓝 2) := by
  have h := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).add_const 2
  rw [zero_add] at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop 0] with k hk
  rw [x,div_pow,sq_sqrt (by positivity)]
  field_simp

private lemma scale_small : Tendsto (fun k => x k / 2) atTop (𝓝[≠] 0) := by
  have h := scale_sq.mul ((tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).pow 4)
  simp only [zero_pow (by decide : 4≠0),mul_zero] at h
  have ht : Tendsto x atTop (𝓝 0) := by
    have hx := h.sqrt
    rw [sqrt_zero] at hx
    apply hx.congr'
    filter_upwards [eventually_gt_atTop 0] with k hk
    rw [show (k:ℝ)^4 * x k^2 * (1/(k:ℝ))^4 = x k ^ 2 by field_simp]
    exact sqrt_sq (by unfold x;positivity)
  refine tendsto_nhdsWithin_iff.mpr ⟨by simpa using ht.div_const 2,?_⟩
  filter_upwards [eventually_gt_atTop 0] with k hk
  change x k/2 ≠ 0
  unfold x
  positivity

private lemma cos_limit : Tendsto (fun k => cos (x k)) atTop (𝓝 1) := by
  have ht := Real.continuous_cos.continuousAt.tendsto.comp
    ((tendsto_nhdsWithin_iff.mp scale_small).1.const_mul 2)
  simpa only [mul_zero,cos_zero,Function.comp_def,
    mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using ht

private lemma log_limit :
    Tendsto (fun k : ℕ => (k:ℝ)^4 * log (cos (x k))) atTop (𝓝 (-1)) := by
  let u k := cos (x k)-1
  have hs := tendsto_sin_div_nhdsNE_zero.comp scale_small
  have hu : Tendsto u atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨by simpa [u] using cos_limit.sub_const 1,?_⟩
    filter_upwards [hs.eventually_ne (by norm_num : (1:ℝ) ≠ 0)] with k hk
    change cos (x k)-1 ≠ 0
    have hn : sin (x k / 2) ≠ 0 := fun he => hk (by simp [Function.comp,he])
    have he := cos_two_mul' (x k/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    nlinarith [sin_sq_add_cos_sq (x k/2),sq_pos_of_ne_zero hn]
  have hl := (hasDerivAt_log one_ne_zero).tendsto_slope_zero.comp hu
  simp only [inv_one,smul_eq_mul,log_one,sub_zero] at hl
  have hw := ((scale_sq.mul (hs.pow 2)).div_const (-2)).mul hl
  norm_num at hw
  apply hw.congr'
  filter_upwards [(tendsto_nhdsWithin_iff.mp hu).2,eventually_gt_atTop 0] with k hk hpos
  have hn : u k ≠ 0 := hk
  have hx : x k ≠ 0 := by unfold x;positivity
  have hz : u k = -2*sin (x k/2)^2 := by
    have he := cos_two_mul' (x k/2)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] at he
    unfold u
    nlinarith [sin_sq_add_cos_sq (x k/2)]
  simp only [show 1+u k=cos (x k) by unfold u;ring]
  rw [show (k:ℝ)^4 * x k^2 * (sin (x k/2) / (x k/2))^2 / (-2) = (k:ℝ)^4 * u k by
    rw [hz];field_simp]
  field_simp

/-- The printed scaling in Section 3.4 fails already at block size two.
The limiting characteristic function at one is exp(−1) instead of the
standard normal value exp(−1/2). -/
public theorem wrong_scale :
    (∀ θ : ℝ, |θ|<1 → (∀ b, 0 < prob θ b) ∧ ∑ b, prob θ b = 1 ∧
      (∑ b, prob θ b * sign b) = θ ∧
      (∑ b, prob θ b * (sign b-θ)^2) = 1-θ^2) ∧
    (∀ m : ℕ, 0 < m → ∀ θ : ℝ, |θ| < 1 →
      (∑ i, binomPMF m ((1+θ)/2) i * (empPauli m i-θ)) = 0 ∧
      (∑ i, binomPMF m ((1+θ)/2) i * (empPauli m i-θ)^4) ≤ 7/(m:ℝ)^2) ∧
    Tendsto test atTop (𝓝 (↑(exp (-1:ℝ)) : ℂ)) ∧
    ¬ Tendsto test atTop (𝓝 (charFun (gaussianReal 0 1) 1)) := by
  have he : Tendsto test atTop (𝓝 (↑(exp (-1:ℝ)) : ℂ)) := by
    apply (Complex.continuous_ofReal.continuousAt.tendsto.comp (Real.continuous_exp.continuousAt.tendsto.comp log_limit)).congr'
    have ht := cos_limit
    filter_upwards [ht.eventually (lt_mem_nhds (by norm_num : (0:ℝ)<1))] with k hk
    have hn : 0 < cos (x k) := by simpa using hk
    rw [char,Function.comp_apply,Function.comp_apply,← Nat.cast_pow,exp_nat_mul,exp_log hn]
  refine ⟨?_,?_,he,fun h => ?_⟩
  · intro θ h
    obtain ⟨h1,h2⟩ := abs_lt.mp h
    refine ⟨fun b => ?_,?_,?_,?_⟩
    · cases b <;> simp [prob,sign] <;> linarith
    all_goals simp [prob,sign];ring
  · intro m hm θ h
    refine ⟨empPauli_mean_sub_zero hm θ,?_⟩
    rw [empPauli_fourth_moment hm θ]
    have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
    have hh := abs_lt.mp h
    have hv : 0 ≤ 1-θ^2 := by nlinarith
    have hv' : (1-θ^2)^2 ≤ 1 := by nlinarith [sq_nonneg θ]
    have h₁ := mul_le_mul_of_nonneg_left hv' (Nat.cast_nonneg m)
    field_simp
    nlinarith [sq_nonneg θ,sq_nonneg (1-θ^2)]
  · have hc : charFun (gaussianReal 0 1) 1 = (↑(exp (-1/2:ℝ)) : ℂ) := by
      rw [charFun_gaussianReal,Complex.ofReal_exp]
      norm_num
    rw [hc] at h
    have ht := exp_injective (Complex.ofReal_injective (tendsto_nhds_unique he h))
    norm_num at ht

end
end QatlibQuantumMeasurement.Papers.FirstOrder10.Blocks
