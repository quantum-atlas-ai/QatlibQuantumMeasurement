module

public import QatlibQuantumMeasurement.Papers.ChrRenner12.ConfidenceRegions

/-!
# Corollary 1 at the printed radius

For the *proof* at a fixed true state choose a purification of it and test
the last n systems against n copies of that purification. The estimator
does not use this test. At the true state it passes with probability one.
Outside the enlarged region its probability on every point of the original
region is at most exp(-n δ²). This argument avoids the faulty cap estimate on
p. 9. We use the Schur average and the product-test Born identities as inputs.
-/

open MeasureTheory
open scoped Classical ComplexOrder

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

private theorem overlap_decay {ε δ D q : ℝ} {n : ℕ} (hn : 0 < n) (hε : 0 < ε)
    (he : ε ≤ 1) (hD : 1 ≤ D) (hq : 0 ≤ q) (hs : q ≤ 1 - δ^2)
    (hr : (2 / (n:ℝ)) * (Real.log (2 / ε) + 2 * Real.log D) ≤ δ^2) :
    q^n ≤ ε / (2*D) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd : 0 < D := by linarith
  have hl := Real.log_nonneg (show 1 ≤ 2 / ε by rw [le_div_iff₀ hε]; linarith)
  rw [div_mul_eq_mul_div, div_le_iff₀ hn'] at hr
  have hh : (n:ℝ) * (-δ^2) ≤ -Real.log (2/ε) - Real.log D := by
    nlinarith [Real.log_nonneg hD]
  calc
    q^n ≤ Real.exp (-δ^2)^n := pow_le_pow_left₀ hq
      (hs.trans (by linarith [Real.add_one_le_exp (-δ^2)])) _
    _ = Real.exp ((n:ℝ)*(-δ^2)) := (Real.exp_nat_mul _ _).symm
    _ ≤ Real.exp (-Real.log (2/ε) - Real.log D) := Real.exp_le_exp.mpr hh
    _ = _ := by
      rw [Real.exp_sub, Real.exp_neg, Real.exp_log (by positivity), Real.exp_log hd]
      field_simp

/-- Corollary 1, pointwise for a fixed true state. The joint test `M b`
consists of the measured effect on the first n systems and the fixed pure
reference test on the last n. Here `q` is the squared overlap of purifications
and `Fsq` the squared fidelity after taking the partial trace. The assumptions
`hschur`, `href`, and `hqF` are the average, product and overlap identities
needed to specialize the operator and measure argument. -/
public theorem corollary1_printed_radius {Ω I J : Type*} [MeasurableSpace Ω]
    [Fintype I] [DecidableEq I] [Fintype J] (μ : Measure Ω) {n d : ℕ}
    (hn : 0 < n) (hd : 0 < d) {ε δ : ℝ} (hε : 0 < ε) (he : ε ≤ 1)
    (M : J → Matrix I I ℂ) (ρ τ P : Matrix I I ℂ)
    (hP : IsStarProjection P) (hschur : ((symDim (2*n) (d^2) : ℝ) : ℂ) • τ = P)
    (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) (hsupp : P * ρ * P = ρ)
    (hM : ∀ b, (M b).PosSemidef) (htrue : ∑ b, (M b * ρ).trace.re = 1)
    (ℓ : J → Ω → ℝ) (q Fsq : Ω → ℝ) (Γ : J → Set Ω)
    (hmeas : ∀ b, MeasurableSet (Γ b)) (hnn : ∀ b x, 0 ≤ ℓ b x)
    (hi : ∀ b, Integrable (ℓ b) μ) (havg : ∑ b, ∫ x, ℓ b x ∂μ = 1)
    (hq : ∀ x, q x ∈ Set.Icc (0:ℝ) 1) (hqF : ∀ x, q x ≤ Fsq x)
    (hint : ∀ b, Integrable (fun x => ℓ b x * q x ^ n) μ)
    (href : ∀ b, (M b * τ).trace.re = ∫ x, ℓ b x * q x ^ n ∂μ)
    (htail : ∀ b, ∫ x in (Γ b)ᶜ, ℓ b x ∂μ ≤
      (∫ x, ℓ b x ∂μ) * (ε / (2 * (symDim (2*n) (d^2) : ℝ))))
    (hr : (2/(n:ℝ)) * (Real.log (2/ε) + 2 * Real.log (symDim (2*n) (d^2))) ≤ δ^2) :
    let covered := fun b => ∃ x ∈ Γ b, 1-δ^2 ≤ Fsq x
    1-ε ≤ ∑ b, if covered b then (M b * ρ).trace.re else 0 := by
  classical
  intro covered
  let D := (symDim (2*n) (d^2) : ℝ)
  have hD : 1 ≤ D := by
    unfold D
    exact_mod_cast (Nat.succ_le_of_lt (symDim_pos (2*n) (d := d^2) (Nat.one_le_pow 2 d hd)))
  have hDp : 0 < D := by linarith
  have hdom := (operator_deFinetti_domination_lemma1 hP hschur hρ htr hsupp).2
  have hb (b : J) (hout : ¬ covered b) :
      (M b * τ).trace.re ≤ (∫ x, ℓ b x ∂μ) * (ε / D) := by
    have hm (x : Ω) (hx : x ∈ Γ b) : q x ^ n ≤ ε / (2*D) := by
      apply overlap_decay hn hε he hD (hq x).1 _ hr
      exact (hqF x).trans (le_of_not_ge fun h => hout ⟨x,hx,h⟩)
    rw [href]
    calc
      _ ≤ ∫ x, ℓ b x * (ε / (2*D)) + (Γ b)ᶜ.indicator (ℓ b) x ∂μ := by
        apply integral_mono (hint b) (((hi b).mul_const _).add ((hi b).indicator (hmeas b).compl))
        intro x
        by_cases hx : x ∈ Γ b
        · simpa [hx] using mul_le_mul_of_nonneg_left (hm x hx) (hnn b x)
        · have hle : ℓ b x * q x ^ n ≤ ℓ b x := mul_le_of_le_one_right (hnn b x) (pow_le_one₀ (hq x).1 (hq x).2)
          simp only [Pi.add_apply, Set.indicator_of_mem (Set.mem_compl hx)]
          exact hle.trans (le_add_of_nonneg_left (mul_nonneg (hnn b x) (by positivity)))
      _ ≤ _ := by
        rw [integral_add ((hi b).mul_const _) ((hi b).indicator (hmeas b).compl),
          integral_mul_const, integral_indicator (hmeas b).compl]
        have h : (∫ x in (Γ b)ᶜ, ℓ b x ∂μ) ≤ (∫ x, ℓ b x ∂μ) * (ε/(2*D)) := htail b
        rw [show ε/D = ε/(2*D)+ε/(2*D) by ring, mul_add]
        exact add_le_add le_rfl h
  have hf : (∑ b, if covered b then 0 else (M b * ρ).trace.re) ≤ ε := by
    let T := fun b => if covered b then 0 else M b
    have hT : ∀ b, (T b).PosSemidef := by
      intro b
      unfold T
      split
      · exact Matrix.PosSemidef.zero
      · exact hM b
    have hR (b) : (T b * τ).trace.re ≤ (∫ x, ℓ b x ∂μ) * (ε / D) := by
      unfold T
      split
      · simpa using mul_nonneg (integral_nonneg (μ := μ) (hnn b)) (div_nonneg hε.le hDp.le)
      · exact hb b (by assumption)
    have h := reliable_predictions_theorem1_matrix T ρ τ _ hDp hT hdom havg hR
    simpa [T, ite_mul, apply_ite Matrix.trace, apply_ite Complex.re] using h
  have hs : (∑ b, if covered b then (M b * ρ).trace.re else 0) +
      (∑ b, if covered b then 0 else (M b * ρ).trace.re) = 1 := by
    rw [← Finset.sum_add_distrib, ← htrue]
    apply Finset.sum_congr rfl
    intro b _
    split <;> simp
  linarith

end QatlibQuantumMeasurement.Papers.ChrRenner12
