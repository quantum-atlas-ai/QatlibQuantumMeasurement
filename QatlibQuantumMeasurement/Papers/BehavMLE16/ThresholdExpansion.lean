module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The low-rank expansion (8) and (16)

We solve for the asymptotic terms of the approximate equation (15),
not the empirical trace equation. Set t = N^(1/10), z = t^4 and
2√N−q = t u². The scaled equation factors by the difference of fifth
powers, giving the second coefficient without a formal series ansatz.
-/

open Real Filter Topology

namespace QatlibQuantumMeasurement.Papers.BehavMLE16

private def divided (b u : ℝ) := b^4 + b^3*u + b^2*u^2 + b*u^3 + u^4

private theorem scaled_limit (z u : ℝ → ℝ) (b : ℝ) (hb : 0 < b)
    (hz : Tendsto z atTop atTop)
    (he : ∀ᶠ x in atTop, 0 ≤ u x ∧ 2*z x*(b^5-u x^5) = b^5*(u x)^2) :
    Tendsto (fun x => z x*(b^2-(u x)^2)) atTop (𝓝 (b^4/5)) := by
  have h : ∀ᶠ x in atTop, 0 < z x ∧ 0 ≤ u x ∧ u x ≤ b ∧
      2*z x*(b-u x)*divided b (u x) = b^5*(u x)^2 := by
    filter_upwards [hz.eventually (eventually_gt_atTop 0),he] with x hx heq
    have h₅ : u x^5 ≤ b^5 := by
      apply sub_nonneg.mp
      apply nonneg_of_mul_nonneg_right _ (show 0 < 2 * z x by positivity)
      rw [heq.2]
      positivity
    refine ⟨hx,heq.1,le_of_pow_le_pow_left₀ (by decide : 5 ≠ 0) hb.le h₅,?_⟩
    unfold divided
    linear_combination heq.2
  have hd : Tendsto (fun x => b-u x) atTop (𝓝 0) := by
    apply squeeze_zero' (g := fun x => (b^3/2) / z x) _ _ (tendsto_const_nhds.div_atTop hz)
    · exact h.mono fun x hx => sub_nonneg.mpr hx.2.2.1
    filter_upwards [h] with x hx
    obtain ⟨hx,hu,hle,hh⟩ := hx
    have hm : b^4 ≤ divided b (u x) := by
      unfold divided
      linarith [show 0 ≤ b^3*u x+b^2*u x^2+b*u x^3+u x^4 by positivity]
    have he₁ := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (show 0 ≤ 2*z x by positivity) (sub_nonneg.mpr hle))
    have he₂ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu hle 2)
      (show 0 ≤ b^5 by positivity)
    rw [le_div_iff₀ hx]
    apply le_of_mul_le_mul_left _ (show 0 < 2*b^4 by positivity)
    linarith
  have hu : Tendsto u atTop (𝓝 b) := by
    simpa using (tendsto_const_nhds (x := b)).sub hd
  have hdiv : Tendsto (fun x => divided b (u x)) atTop (𝓝 (divided b b)) :=
    (show Continuous (divided b) by unfold divided;fun_prop).continuousAt.tendsto.comp hu
  have hh : divided b b = 5*b^4 := by unfold divided;ring
  have hn : 2 * divided b b ≠ 0 := by rw [hh];positivity
  have hq := (((hu.pow 2).const_mul (b^5)).mul (tendsto_const_nhds.add hu :
    Tendsto (fun x => b+u x) atTop (𝓝 (b+b)))).div (hdiv.const_mul 2) hn
  rw [show b^5*b^2*(b+b)/(2*divided b b) = b^4/5 by rw [hh];field_simp;ring] at hq
  refine hq.congr' ?_
  filter_upwards [h] with x hx
  obtain ⟨_,hu,_,heq⟩ := hx
  have hp : 0 < divided b (u x) := by unfold divided;positivity
  simp only [Pi.div_apply]
  rw [div_eq_iff (by positivity),← heq]
  ring


/-- The trace equation after the leading edge expansion, Eq. (15).
N denotes the kernel size in the noise units of the paper. -/
public noncomputable def edgeEquation (r N q : ℝ) : Prop :=
  q ≤ 2*√N ∧ r*q = 4/(15*π) * N^(1/4:ℝ) * (2*√N-q)^(5/2:ℝ)

/-- The approximation has a physical root, so the expansion below
describes an attainable solution of the approximate equation. -/
public theorem edge_root (r N : ℝ) (hr : 0 < r) (hN : 0 < N) :
    ∃ q : ℝ, 0 ≤ q ∧ edgeEquation r N q := by
  let f := fun q : ℝ => r*q - 4/(15*π) * N^(1/4:ℝ) * (2*√N-q)^(5/2:ℝ)
  have hc : Continuous f := by unfold f; fun_prop (disch := norm_num)
  have h0 : f 0 ≤ 0 := by
    simp only [f,mul_zero,sub_zero,zero_sub,neg_nonpos]
    positivity
  have h1 : 0 ≤ f (2*√N) := by
    simp only [f,sub_self,zero_rpow (by norm_num : (5/2:ℝ) ≠ 0),mul_zero,sub_zero]
    positivity
  obtain ⟨q,hq,he⟩ := intermediate_value_Icc (by positivity : (0:ℝ) ≤ 2*√N)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc (f 0) (f (2*√N)) from ⟨h0,h1⟩)
  exact ⟨q,hq.1,hq.2,sub_eq_zero.mp he⟩

private theorem scaled_relation {r N q b : ℝ} (hb : 2*b^5 = 15*π*r) (hN : 0 < N)
    (h : edgeEquation r N q) :
    let u := √((2*√N-q)/N^(1/10:ℝ))
    2*N^(2/5:ℝ)*(b^5-u^5) = b^5*u^2 := by
  intro u
  have hu : 0 ≤ u := sqrt_nonneg _
  have hsub : 2*√N-q = N^(1/10:ℝ)*u^2 := by
    unfold u
    rw [Real.sq_sqrt (div_nonneg (sub_nonneg.mpr h.1) (by positivity)),mul_div_cancel₀ _ (by positivity)]
  have hpow : N^(1/4:ℝ)*(2*√N-q)^(5/2:ℝ) = √N*u^5 := by
    rw [hsub, Real.mul_rpow (by positivity) (sq_nonneg _), ← Real.rpow_mul hN.le,
      ← Real.rpow_natCast_mul hu, ← mul_assoc, ← Real.rpow_add hN, Real.sqrt_eq_rpow]
    norm_num
  have hroot := h.2
  rw [mul_assoc (4/(15*π)) _ _,hpow] at hroot
  have hX : 15*π*r*q = 4*√N*u^5 := by
    rw [mul_assoc (15*π) r q,hroot]
    field_simp
  rw [← hb] at hX
  have hs : √N = N^(1/10:ℝ)*N^(2/5:ℝ) := by
    rw [← Real.rpow_add hN, Real.sqrt_eq_rpow]
    norm_num
  rw [hs] at hsub hX
  apply mul_left_cancel₀ (show N^(1/10:ℝ) ≠ 0 by positivity)
  linear_combination b^5*hsub + hX/2

/-- Eqs. (8) and (16), for any solution of (15) at sufficiently large
kernel size and fixed positive rank. The remainder after the two
correction terms is little-o of N^(-3/10). -/
public theorem threshold_expansion (r : ℝ) (hr : 0 < r) (q : ℝ → ℝ)
    (hq : ∀ᶠ N in atTop, edgeEquation r N (q N)) :
    Tendsto (fun N : ℝ => N^(3/10:ℝ) *
      (q N - 2*√N + (240*r*π)^(2/5:ℝ)/4*N^(1/10:ℝ))) atTop
      (𝓝 ((240*r*π)^(4/5:ℝ)/80)) := by
  let b := (240*r*π)^(1/5:ℝ)/2
  let u := fun N => √((2*√N-q N)/N^(1/10:ℝ))
  have hb : 2*b^5 = 15*π*r := by
    unfold b
    rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring
  have h2 : b^2 = (240*r*π)^(2/5:ℝ)/4 := by
    unfold b
    rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
  have h4 : b^4/5 = (240*r*π)^(4/5:ℝ)/80 := by
    unfold b
    rw [div_pow,← Real.rpow_mul_natCast (by positivity)]
    norm_num
    ring
  have hl := scaled_limit (fun N => N^(2/5:ℝ)) u b (by unfold b;positivity)
    (tendsto_rpow_atTop (by norm_num)) (by
      filter_upwards [eventually_gt_atTop 0,hq] with N hN he
      exact ⟨sqrt_nonneg _,scaled_relation hb hN he⟩)
  rw [h4] at hl
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0,hq] with N hN he
  have hh : N^(2/5:ℝ) = N^(3/10:ℝ)*N^(1/10:ℝ) := by
    rw [← Real.rpow_add hN]
    norm_num
  unfold u
  rw [h2,hh,sq_sqrt (div_nonneg (sub_nonneg.mpr he.1) (by positivity))]
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.BehavMLE16
