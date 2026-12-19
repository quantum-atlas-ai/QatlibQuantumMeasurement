module

public import QatlibQuantumMeasurement.Papers.CSBounds12.MatrixBernsteinAndDFE
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Theorem 6 of arXiv:1205.2300v2

The packing separation must leave a positive margin. We track this margin explicitly
in both the leading constant and the dimension threshold. The premise on the risk
is the finite Fano bound from Lemma 4 with the packing size and bias from Lemma 5.
-/

open Real

namespace QatlibQuantumMeasurement.Papers.CSBounds12

/-- Theorem 6, conditional on the finite Fano estimate. For fixed error probability
`δ < 1` and a uniform positive lower bound `gap` on `1 - r/d - ε`, the required
number of copies is Ω(r²d²/log d), uniformly in rank. The argument does not
assume that Lemma 5's exponent stays bounded away from zero at the endpoint. -/
public theorem theorem6_copy_lower_bound (δ gap : ℝ) (hδ : δ < 1) (hg : 0 < gap) :
    ∃ C > (0 : ℝ), ∃ d₀ : ℝ, ∀ (d r ε t M : ℝ),
      d₀ ≤ d → 1 ≤ r → 0 < ε → gap ≤ 1 - r / d - ε → 0 ≤ t →
      let c := log (8 / π) / (2 * r * d) + (1 - r / d - ε) ^ 2 / 32
      let biasSq := 4 * log (d ^ 4 * π / 8) / (r * d)
      1 - (4 * biasSq * t + 1) / (c * r * d / log 2) ≤ M → M ≤ δ →
      C * (r ^ 2 * d ^ 2 / log d) ≤ t := by
  have hlog2 : 0 < log 2 := log_pos (by norm_num)
  have hδ' : 0 < 1 - δ := sub_pos.mpr hδ
  let a := (1 - δ) * (gap ^ 2 / 32) / log 2
  have ha : 0 < a := by unfold a; positivity
  refine ⟨a / 128, by positivity, max 2 (2 / a), ?_⟩
  intro d r ε t M hd hr _ hgap ht c biasSq hlow hup
  obtain ⟨hd2, hdA⟩ := max_le_iff.mp hd
  have hd' : 0 < d := by linarith
  have hr' : 0 < r := by linarith
  have hrd : 0 < r * d := mul_pos hr' hd'
  have hlog : 0 < log d := log_pos (by linarith)
  have hpi : π < 8 := by linarith [pi_lt_d2]
  have hc : gap ^ 2 / 32 ≤ c := by
    have hpos := log_pos ((lt_div_iff₀ pi_pos).mpr (by linarith) : 1 < 8 / π)
    unfold c
    exact le_add_of_nonneg_of_le (by positivity)
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ hg.le hgap 2) (by norm_num))
  have hc' : 0 < c := lt_of_lt_of_le (by positivity) hc
  have hsize : 2 ≤ a * (r * d) := by
    rw [div_le_iff₀ ha] at hdA
    calc
      2 ≤ a * d := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left hd'.le hr) ha.le
  have hscale : a * (r * d) ≤ (1 - δ) * (c * r * d / log 2) := by
    unfold a
    convert mul_le_mul_of_nonneg_left hc (show 0 ≤ (1 - δ) * r * d / log 2 by positivity)
      using 1 <;> ring
  have hFano : (1 - δ) * (c * r * d / log 2) ≤ 4 * biasSq * t + 1 := by
    rw [← le_div_iff₀ (by positivity : 0 < c * r * d / log 2)]
    linarith
  have hL : log (d ^ 4 * π / 8) ≤ 4 * log d := by
    have h := Real.log_le_log (show 0 < d ^ 4 * π / 8 by positivity)
      (show d ^ 4 * π / 8 ≤ d ^ 4 by
        rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 8)]
        exact mul_le_mul_of_nonneg_left hpi.le (by positivity))
    simpa only [Real.log_pow, Nat.cast_ofNat] using h
  have hb : biasSq ≤ 16 * log d / (r * d) :=
    div_le_div_of_nonneg_right (by linarith) hrd.le
  have h : a * (r * d) ≤ 128 * log d / (r * d) * t := by
    have hbt := mul_le_mul_of_nonneg_right hb ht
    rw [show 128 * log d / (r * d) = 8 * (16 * log d / (r * d)) by ring]
    linarith
  rw [div_mul_eq_mul_div (128 * log d) (r * d) t, le_div_iff₀ hrd] at h
  rw [← mul_div_assoc, div_le_iff₀ hlog]
  linarith

end QatlibQuantumMeasurement.Papers.CSBounds12
