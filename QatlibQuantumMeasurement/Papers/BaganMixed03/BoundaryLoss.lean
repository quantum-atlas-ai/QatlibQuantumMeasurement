module
public import QatlibQuantumMeasurement.Papers.BaganMixed03.BuresOptimalGuess

/-! The equatorial prior has uniform coordinate z = √(1-r²). Estimate how
much invalid raw outcomes near z=0 contribute to two different risks. -/
@[expose] public section
namespace QatlibQuantumMeasurement.Papers.BaganMixed03
open MeasureTheory

/-- The formulas (1) and (2) use different powers of fidelity, already
for the maximally mixed state and a pure report. -/
theorem root_convention :
    Real.sqrt (1/2) + Real.sqrt 0 ≠ qubitBuresFidelity 0 ![1,0,0] ∧
    (Real.sqrt (1/2) + Real.sqrt 0)^2 = qubitBuresFidelity 0 ![1,0,0] := by
  have h : qubitBuresFidelity 0 ![1,0,0] = 1/2 := by
    norm_num [qubitBuresFidelity, eucDot, eucNormSq, Fin.sum_univ_succ]
  rw [h, Real.sqrt_zero, add_zero, Real.sq_sqrt (by norm_num)]
  refine ⟨?_, rfl⟩
  intro he
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 1/2)]

private theorem scalar (x : ℝ) :
    x^2 ≤ 1/32 - 16*x + x^4/256 + 1536*(if 1/4096 < x then 1 else 0) := by
  have hh : 0 ≤ x^4 := by positivity
  by_cases hb : 32 ≤ |x|
  · have h : 1024 ≤ x^2 := by nlinarith [sq_abs x]
    split <;> nlinarith [mul_nonneg (show 0 ≤ x^2 - 1024 by linarith) (sq_nonneg x),
      sq_nonneg (x-8)]
  rw [not_le, abs_lt] at hb
  split
  · nlinarith [hb.1, hb.2]
  · by_cases ha : x ≤ -16
    · nlinarith [mul_nonneg (show 0 ≤ x^2 - 256 by nlinarith) (sq_nonneg x)]
    · nlinarith

/-- The boundary sector. The projected fluctuation, in units of s²,
has bounded fourth moment and nondegenerate variance. A positive fraction
of the raw reports therefore lie outside the physical disk. -/
theorem invalid_fraction {I : Type} [Fintype I] (p x : I → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (h₁ : ∑ i, p i * x i = 0)
    (h₂ : 1/4 ≤ ∑ i, p i * x i ^ 2) (h₄ : ∑ i, p i * x i ^ 4 ≤ 16)
    {s r z : ℝ} (hs' : 0 < s) (hr : 0 ≤ r) (hu : r^2+z^2=1)
    (hz : z ∈ Set.Icc (s/128) (s/64)) (R : I → ℝ) (hR : ∀ i, r + s^2 * x i ≤ R i) :
    1/16384 ≤ ∑ i, p i * (if 1 < R i then (1:ℝ) else 0) := by
  have h (i : I) : x i ^ 2 ≤ 1/32 - 16*x i + x i ^ 4 / 256 +
      1536 * (if 1 < R i then (1:ℝ) else 0) := by
    apply (scalar (x i)).trans
    have hi : 1/4096 < x i → 1 < R i := by
      intro hx
      have hsmall : z^2 ≤ s^2/4096 := by nlinarith [hz.1, hz.2]
      nlinarith [hR i, mul_lt_mul_of_pos_left hx (sq_pos_of_pos hs'),
        show r ≤ 1 by nlinarith [sq_nonneg z], mul_nonneg hr (show 0 ≤ 1-r by nlinarith [sq_nonneg z])]
    split_ifs <;> first | linarith | tauto
  have he := (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => mul_le_mul_of_nonneg_left (h i) (hp i)))
  simp only [mul_add, mul_sub, ← mul_div_assoc, mul_one, mul_left_comm (p _) 16,
    mul_left_comm (p _) 1536, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_div,
    ← Finset.mul_sum, hs, h₁] at he
  linarith

/-- A unit-boundary report loses at least z²/4. Integrating on
[s/128,s/64] gives contributions of orders s and s³, respectively, to
discard probability and ML infidelity at s = N^(−1/4). -/
theorem boundary_rates (s : ℝ) (hs : 0 < s) (p L : ℝ → ℝ)
    (hp : IntervalIntegrable p volume (s/128) (s/64))
    (hl : IntervalIntegrable L volume (s/128) (s/64))
    (hb : ∀ z ∈ Set.Icc (s/128) (s/64), 1/16384 ≤ p z ∧ p z * (z^2/4) ≤ L z) :
    s / 2097152 ≤ (∫ z in s/128..s/64, p z) ∧
    s ^ 3 / 137438953472 ≤ (∫ z in s/128..s/64, L z) := by
  have h : s/128 ≤ s/64 := by linarith
  constructor
  · convert intervalIntegral.integral_mono_on h (intervalIntegrable_const (c := (1/16384:ℝ))) hp
      (fun z hz => (hb z hz).1) using 1
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring
  · convert intervalIntegral.integral_mono_on h
      (intervalIntegrable_const (c := 1/16384 * ((s/128)^2 / 4))) hl (fun z hz =>
        (mul_le_mul (hb z hz).1 (by nlinarith [hz.1]) (by positivity)
          (by linarith [(hb z hz).1])).trans (hb z hz).2) using 1
    rw [intervalIntegral.integral_const, smul_eq_mul]
    ring

end QatlibQuantumMeasurement.Papers.BaganMixed03
