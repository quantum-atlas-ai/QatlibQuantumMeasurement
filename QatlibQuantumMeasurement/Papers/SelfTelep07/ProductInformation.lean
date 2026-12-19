module

public import QatlibQuantumMeasurement.Papers.SelfTelep07.SelfTeleportation
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination

/-!
# Fisher information and the angle comparison in §§5.2–5.3

For a fixed interactive protocol on a product input the probability of a
complete transcript factors into two local likelihoods. Normalization
persists when the two local input parameters vary independently. Two
one-variable differentiations therefore kill each mixed score term.

The Fisher comparison in (10) is separated from the asserted quadratic
expansion of the loss before (7). That expansion fails already on a real
great circle of pure states.
-/

open Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.SelfTelep07

variable {ι : Type*} [Fintype ι]

private lemma cross (p q : ι → ℝ → ℝ) (a b : ι → ℝ)
    (hp : ∀ i, HasDerivAt (p i) (a i) 0) (hq : ∀ i, HasDerivAt (q i) (b i) 0)
    (hn : ∀ s t, ∑ i, p i s * q i t = 1) : ∑ i, a i * b i = 0 := by
  have hz (t : ℝ) : ∑ i, a i * q i t = 0 := by
    have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hp i).mul_const (q i t))
    simp only [hn] at h
    exact h.unique (hasDerivAt_const 0 (1 : ℝ))
  have h := HasDerivAt.fun_sum (u := Finset.univ) (fun i _ => (hq i).const_mul (a i))
  simp only [hz] at h
  exact h.unique (hasDerivAt_const 0 (0 : ℝ))

/-- Lemma 1, the transcript calculation in §5.3. p and q are the local
likelihoods along each coordinate line. They agree at the base point
with P and Q. The local scores keep the opposite input frozen. -/
public theorem transcript_fisher_split {d : ℕ}
    (P Q : ι → ℝ) (hp : ∀ x, 0 < P x) (hq : ∀ x, 0 < Q x)
    (p q : Fin d → ι → ℝ → ℝ) (a b : ι → Fin d → ℝ)
    (hp₀ : ∀ i x, p i x 0 = P x) (hq₀ : ∀ i x, q i x 0 = Q x)
    (hp' : ∀ i x, HasDerivAt (p i x) (a x i) 0)
    (hq' : ∀ i x, HasDerivAt (q i x) (b x i) 0)
    (hn : ∀ i j s t, ∑ x, p i x s * q j x t = 1) :
    let μ := fun x => P x * Q x
    let score := fun x k => (a x k * Q x + P x * b x k) / μ x
    (∀ i x, HasDerivAt (fun t => p i x t * q i x t) (a x i * Q x + P x * b x i) 0) ∧
    fisherMatrix d μ score =
      fisherMatrix d μ (fun x k => a x k / P x) + fisherMatrix d μ (fun x k => b x k / Q x) := by
  intro μ score
  constructor
  · intro i x
    simpa only [hp₀, hq₀] using (hp' i x).fun_mul (hq' i x)
  ext i j
  have hc (i j : Fin d) : ∑ x, a x i * b x j = 0 :=
    cross (p i) (q j) _ _ (hp' i) (hq' j) (hn i j)
  simp only [fisherMatrix, fisherInformation, Matrix.add_apply]
  conv_rhs => rw [← add_zero (∑ x, _ * (a x i / P x) * (a x j / P x))]
  rw [← hc i j]
  conv_rhs => rw [← add_zero (∑ x, _ * (b x i / Q x) * (b x j / Q x))]
  rw [← hc j i]
  simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hP := (hp x).ne'
  have hQ := (hq x).ne'
  unfold score μ
  field_simp
  ring

/-- The two-parameter comparison following Eq. (10). Use y = βᴮ for the
plus orientation and y = −βᴮ for the minus orientation. Equality holds
exactly when the signed angles agree. -/
public theorem angle_comparison_eq10 (a b x y : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hx : x^2 ≤ 1) (hy : y^2 ≤ 1) :
    let global := 1 + Real.sqrt (1 - ((a*x+b*y)/(a+b))^2)
    let localValue := (a * (1 + Real.sqrt (1 - x^2)) + b * (1 + Real.sqrt (1 - y^2))) / (a+b)
    localValue ≤ global ∧ (localValue = global ↔ x = y) := by
  intro global localValue
  let u := Real.sqrt (1 - x^2)
  let v := Real.sqrt (1 - y^2)
  let z := (a*x+b*y)/(a+b)
  let w := (a*u+b*v)/(a+b)
  have hu : u^2 = 1 - x^2 := Real.sq_sqrt (sub_nonneg.mpr hx)
  have hv : v^2 = 1 - y^2 := Real.sq_sqrt (sub_nonneg.mpr hy)
  have hd : 0 < a+b := by positivity
  have hw : 0 ≤ w := by unfold w u v; positivity
  have hid : (1 - z^2) - w^2 = a*b*((x-y)^2+(u-v)^2)/(a+b)^2 := by
    unfold z w
    field_simp
    linear_combination -(a^2+a*b) * hu - (b^2+a*b) * hv
  have hw2 : w^2 ≤ 1-z^2 := sub_nonneg.mp (by rw [hid]; positivity)
  have he : localValue = 1 + w := by
    unfold localValue w u v
    field_simp
    ring
  rw [he]
  change 1 + w ≤ 1 + Real.sqrt (1-z^2) ∧ (1 + w = 1 + Real.sqrt (1-z^2) ↔ x = y)
  have hr := Real.sq_sqrt ((sq_nonneg w).trans hw2)
  refine ⟨by nlinarith [Real.sqrt_nonneg (1-z^2)], ?_, ?_⟩
  · intro h
    have hzero : a*b*((x-y)^2+(u-v)^2)/(a+b)^2 = 0 := by
      rw [← hid, show w = Real.sqrt (1-z^2) by linarith, hr, sub_self]
    by_contra hne
    have h₁ : 0 < (x-y)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne)
    exact (ne_of_gt (by positivity : 0 < a*b*((x-y)^2+(u-v)^2)/(a+b)^2)) hzero
  · intro heq
    have hu' : u = v := by rw [show u = Real.sqrt (1-x^2) from rfl, heq]
    rw [heq, hu'] at hid
    simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      add_zero, mul_zero, zero_div] at hid
    nlinarith [Real.sqrt_nonneg (1-z^2)]

/-- The loss printed just before (7) is first order in the rotation angle.
The two pure vectors are (1,0) and (cos t,sin t), so the normalized loss
has limit one. No quadratic coefficient can give that limit. -/
public theorem erratum_e001_root_loss :
    let loss := fun t : ℝ => Real.sqrt (1 - Real.cos t ^ 2)
    Tendsto (fun t : ℝ => loss t / |t|) (𝓝[≠] 0) (𝓝 1) ∧
      ∀ c : ℝ, ¬ Tendsto (fun t : ℝ => (loss t - c*t^2) / t^2) (𝓝[≠] 0) (𝓝 0) := by
  intro loss
  have h : Tendsto (fun t : ℝ => loss t / |t|) (𝓝[≠] 0) (𝓝 1) := by
    have ht := Real.tendsto_sin_div_nhdsNE_zero.abs
    have he (t : ℝ) : loss t = |Real.sin t| := by
      unfold loss
      rw [show 1 - Real.cos t ^ 2 = Real.sin t ^ 2 by linarith [Real.sin_sq_add_cos_sq t], Real.sqrt_sq_eq_abs]
    simpa only [he, abs_div, abs_one] using ht
  refine ⟨h, fun c hc => ?_⟩
  have hzero : Tendsto (fun t : ℝ => |t|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds
      (s := ({0} : Set ℝ)ᶜ) (continuous_abs.tendsto (0 : ℝ)))
  have hm := (hc.add (tendsto_const_nhds (x := c))).mul hzero
  have hb : Tendsto (fun t : ℝ => loss t / |t|) (𝓝[≠] 0) (𝓝 0) := by
    rw [mul_zero] at hm
    apply hm.congr'
    filter_upwards [self_mem_nhdsWithin] with t ht
    have ht0 : t ≠ 0 := ht
    change ((loss t - c*t^2)/t^2 + c) * |t| = _
    field_simp
    rw [sq_abs]
    ring
  exact one_ne_zero (tendsto_nhds_unique h hb)

end QatlibQuantumMeasurement.Papers.SelfTelep07
