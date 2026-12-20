module
public import QatlibQuantumMeasurement.Papers.BaganPure04.BestGuess
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp

/-! The optimization in Appendix B and the leading terms of the local risks. -/
@[expose] public section
namespace QatlibQuantumMeasurement.Papers.BaganPure04
open Filter Topology Real

/-- Appendix B. Among the directions of any rank-one POVM there is a
direction whose antipodal pair, with equal weights, is at least as good.
The posterior vector and second-moment map are arbitrary. -/
theorem projective_suffices {I : Type} [Nonempty I] [Fintype I] (c : I → ℝ)
    (u : I → Bloch) (hc : ∀ i, 0 ≤ c i) (hs : ∑ i, c i = 1)
    (hu : ∀ i, ‖u i‖ = 1) (hb : ∑ i, c i • u i = 0)
    (v : Bloch) (A : Bloch →ₗ[ℝ] Bloch) :
    ∃ i, ‖u i‖ = 1 ∧ (∑ j, c j * ‖v + A (u j)‖) ≤ (‖v + A (u i)‖ + ‖v - A (u i)‖) / 2 := by
  let p j := (‖v + A (u j)‖ + ‖v - A (u j)‖) / 2
  obtain ⟨i, _, h⟩ := Finset.exists_max_image Finset.univ p Finset.univ_nonempty
  refine ⟨i, hu i, ?_⟩
  have h₀ (j) : p j ≤ p i := h j (Finset.mem_univ j)
  have hn : 0 ≤ p i := by unfold p; positivity
  change _ ≤ p i
  rcases hn.eq_or_lt with hpi | hpi
  · rw [← hpi]
    apply Finset.sum_nonpos
    intro j _
    apply mul_nonpos_of_nonneg_of_nonpos (hc j)
    have hj := h₀ j
    rw [← hpi] at hj
    unfold p at hj
    linarith [norm_nonneg (v - A (u j))]
  have hmajor (j) : p i * ‖v + A (u j)‖ ≤ p i * p i + inner ℝ v (A (u j)) := by
    have hn' : 0 ≤ p i - (‖v + A (u j)‖ - ‖v - A (u j)‖) / 2 := by
      have := h₀ j
      dsimp [p] at *
      linarith [norm_nonneg (v - A (u j))]
    have prod := mul_nonneg (sub_nonneg.mpr (h₀ j)) hn'
    change 0 ≤ (p i - (_ + _) / 2) * _ at prod
    nlinarith [norm_add_sq_real v (A (u j)), norm_sub_sq_real v (A (u j))]
  have ha : ∑ j, c j * inner ℝ v (A (u j)) = 0 := by
    simp only [← real_inner_smul_right, ← inner_sum, ← map_smul, ← map_sum, hb, map_zero, inner_zero_right]
  apply le_of_mul_le_mul_left _ hpi
  calc
    _ = ∑ j, c j * (p i * ‖v + A (u j)‖) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _
    _ ≤ ∑ j, c j * (p i * p i + inner ℝ v (A (u j))) :=
      Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hmajor j) (hc j)
    _ = _ := by simp only [mul_add, Finset.sum_add_distrib, ha, ← Finset.sum_mul, hs, one_mul, add_zero]

/-- The radial average in (86) after the azimuthal average of the
positive loss coefficient. Here u is the absolute polar cosine. -/
theorem tomography_average :
    (∫ u in (0:ℝ)..1, 3/4 * (1 - u^2 + 2*u^3 / √(1 + 3*u^2))) = 13/18 ∧
    3/2 * (13/18:ℝ) = 13/12 := by
  refine ⟨?_, by norm_num⟩
  let g (u : ℝ) := 3/4 * (u - u^3/3 + (2/27)*(3*u^2 - 2)*√(1 + 3*u^2))
  have hd (u : ℝ) : HasDerivAt g (3/4 * (1-u^2 + 2*u^3/√(1+3*u^2))) u := by
    have hp : 0 < 1 + 3*u^2 := by positivity
    have ha := hasDerivAt_id' u
    have h := (ha.sub ((ha.pow 3).div_const 3)).add
      (((((ha.pow 2).const_mul 3).sub_const 2).const_mul (2/27)).mul
        ((((ha.pow 2).const_mul 3).const_add 1).sqrt hp.ne'))
    convert h.const_mul (3/4) using 1
    norm_num [Pi.pow_apply]
    field_simp
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2 * 3)]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (f := g) (fun x _ => hd x)]
  · norm_num [g, show Real.sqrt (4:ℝ) = 2 by rw [Real.sqrt_eq_iff_eq_sq] <;> norm_num]
  · apply Continuous.intervalIntegrable
    have : ∀ x : ℝ, √(1+3*x^2) ≠ 0 := fun _ => by positivity
    fun_prop

/-- The final adaptive expression (A23)–(A25) for λ=1 gives the
three-dimensional collective limit with a vanishing pilot fraction. -/
theorem pilot_limit {pilot loss₀ rem : ℕ → ℝ}
    (hp : Tendsto (fun n => pilot n / n) atTop (𝓝 0))
    (h₀ : Tendsto loss₀ atTop (𝓝 0)) (hr : Tendsto (fun n => n * rem n) atTop (𝓝 0)) :
    Tendsto (fun n : ℕ => n * ((1 - 4 * loss₀ n) / (n - pilot n) + rem n)) atTop (𝓝 1) := by
  have h := (((tendsto_const_nhds (x := (1:ℝ))).sub (h₀.const_mul 4)).div
    ((tendsto_const_nhds (x := (1:ℝ))).sub hp) (by norm_num)).add hr
  norm_num at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  rw [show 1 - pilot n / (n:ℝ) = (n - pilot n) / (n:ℝ) by rw [sub_div, div_self hn'], div_div_eq_mul_div]
  ring
open MeasureTheory

/-- Equations (89)–(93). The two spin signs have been summed. A
quarter-turn around the true state preserves the isotropic law, exchanges
the diagonal entries and negates the cross entry. -/
theorem isotropic_information {X : Type} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (T : X ≃ᵐ X) (ht : MeasurePreserving T μ μ)
    (x y z : X → ℝ) (hrot : ∀ t, x (T t) = x t ∧ y (T t) = z t ∧ z (T t) = -y t)
    (hu : ∀ᵐ t ∂μ, x t ^ 2 + y t ^ 2 + z t ^ 2 = 1 ∧ x t ^ 2 ≠ 1)
    (hy : Integrable (fun t => y t ^ 2 / (1 - x t ^ 2)) μ)
    (hz : Integrable (fun t => z t ^ 2 / (1 - x t ^ 2)) μ) :
    (∫ t, y t ^ 2 / (1 - x t ^ 2) ∂μ) = 1/2 ∧
    (∫ t, z t ^ 2 / (1 - x t ^ 2) ∂μ) = 1/2 ∧
    (∫ t, y t * z t / (1 - x t ^ 2) ∂μ) = 0 := by
  have h1 := ht.integral_comp T.measurableEmbedding (fun t => y t ^ 2 / (1 - x t ^ 2))
  have h2 := ht.integral_comp T.measurableEmbedding (fun t => y t * z t / (1 - x t ^ 2))
  simp only [fun t => (hrot t).1, fun t => (hrot t).2.1, fun t => (hrot t).2.2,
    mul_neg, neg_div, integral_neg] at h2
  simp only [fun t => (hrot t).1, fun t => (hrot t).2.1] at h1
  have h3 : (∫ t, y t ^ 2 / (1 - x t ^ 2) ∂μ) + (∫ t, z t ^ 2 / (1 - x t ^ 2) ∂μ) = 1 := by
    rw [← integral_add hy hz]
    refine Eq.trans (b := ∫ _t, (1:ℝ) ∂μ) ?_ (by simp)
    apply integral_congr_ae
    filter_upwards [hu] with t h
    rw [← add_div, show y t ^ 2 + z t ^ 2 = 1 - x t ^ 2 by linarith [h.1],
      div_self (sub_ne_zero.mpr h.2.symm)]
  have he : (∫ t, z t * y t / (1 - x t ^ 2) ∂μ) =
      (∫ t, y t * z t / (1 - x t ^ 2) ∂μ) := by simp only [mul_comm (z _)]
  exact ⟨by linarith, by linarith, by linarith⟩

/-- Azimuthal integration in (85) for 0 < u = |cos θ|. On a quadrant
of 2φ, set t = tan (2φ). The loss integrand includes dt/(1+t²). -/
theorem azimuth_average (u : ℝ) (hu : 0 < u) :
    Tendsto (fun R : ℝ => (2/π) * ∫ t in (0:ℝ)..R,
      3/4 * ((1-u^2) * (1+t^2)⁻¹ + 4*u^4 / (4*u^2 + (1+3*u^2)*t^2)))
      atTop (𝓝 (3/4 * (1-u^2 + 2*u^3 / √(1+3*u^2)))) := by
  let c := 2*u / √(1+3*u^2)
  have hc : 0 < c := by unfold c; positivity
  have h : Tendsto arctan atTop (𝓝 (π/2)) := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have he := (((h.const_mul (1-u^2)).add
    ((h.comp (tendsto_id.atTop_div_const hc)).const_mul (2*u^3/√(1+3*u^2)))).const_mul
      (3/4 : ℝ)).const_mul (2/π)
  have eq (t : ℝ) : 4*u^4 / (4*u^2 + (1+3*u^2)*t^2) =
      2*u^3/√(1+3*u^2) * (c / (c^2+t^2)) := by
    unfold c
    rw [div_pow, sq_sqrt (by positivity)]
    field_simp
    ring_nf
    rw [Real.sq_sqrt (by positivity : 0 ≤ 1 + u ^ 2 * 3)]
    ring
  have hh : (2/π)*(3/4*((1-u^2)*(π/2)+2*u^3/√(1+3*u^2)*(π/2))) =
      3/4*(1-u^2+2*u^3/√(1+3*u^2)) := by field_simp
  rw [hh] at he
  refine he.congr (fun R => ?_)
  simp only [eq]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_div_sq_add_sq,
    integral_inv_one_add_sq]
  · simp
  · exact Continuous.intervalIntegrable (by fun_prop (disch := intros; positivity)) _ _
  · exact Continuous.intervalIntegrable (by fun_prop (disch := intros; positivity)) _ _

end QatlibQuantumMeasurement.Papers.BaganPure04
