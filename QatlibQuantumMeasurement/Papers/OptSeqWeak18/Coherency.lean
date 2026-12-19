module

public import QatlibQuantumMeasurement.Papers.OptSeqWeak18.SpinLimit
public import QatlibQuantumMeasurement.Papers.OptSeqWeak18.SequentialWeakMeasurement
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.LinearCombination

/-!
# Coherency, Eq. (19)

The finite sum is exact for the spectrum in Eq. (9). Its leading
deficit coefficient is determined by the first excited level.
-/

open Filter Real Topology

namespace QatlibQuantumMeasurement.Papers.OptSeqWeak18

noncomputable section

private def slope (N : ℕ) (z : ℝ) :=
  ∑ i ∈ Finset.range N, (i+1:ℝ)*z^i

/-- Squared mean spin divided by J², in an axis diagonalizing the effect.
Here z = exp(−2|α|), and J=N/2. -/
public def spinCoherency (N : ℕ) (z : ℝ) : ℝ :=
  ((∑ k ∈ Finset.range (N+1), ((N:ℝ)/2-k)*z^k) / ((N:ℝ)/2 * partitionSum N z))^2

private theorem slope_eq (N : ℕ) (z : ℝ) :
    z * slope N z * (1-z) = ∑ i ∈ Finset.range N, (z^(i+1) - z^(N+1)) := by
  simp only [slope,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  induction N with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ (f := fun i => z^(i+1))]
    push_cast
    linear_combination ih

private theorem spin_ratio (N : ℕ) (hN : 0 < N) (z : ℝ) (hz : 0 ≤ z) :
    spinCoherency N z = (1-z*(2*slope N z / (N*partitionSum N z)))^2 := by
  have ht : (∑ k ∈ Finset.range (N+1), ((N:ℝ)/2-k)*z^k) =
      (N:ℝ)/2 * partitionSum N z - z*slope N z := by
    simp only [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero,zero_mul,add_zero,Nat.cast_add,Nat.cast_one,slope,Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  have hp := partition_positive N hz
  rw [spinCoherency, ht]
  congr 1
  field_simp

/-- The exact finite sum in the first line of (19), with level index m=i+1. -/
public theorem finite_coherency_eq19 (N : ℕ) (hN : 0 < N) (z : ℝ) (hz : 0 ≤ z) (hu : z < 1) :
    spinCoherency N z = (1 - ((N:ℝ)/2)⁻¹ *
      ∑ i ∈ Finset.range N, z^(i+1) * (1-z^(N-i)) / (1-z^(N+1)))^2 := by
  have hden : partitionSum N z * (1-z) = 1-z^(N+1) := geom_sum_mul_neg z _
  have hn (i : ℕ) (hi : i ∈ Finset.range N) :
      z^(i+1) * (1-z^(N-i)) = z^(i+1) - z^(N+1) := by
    rw [mul_sub,mul_one,← pow_add,show i+1+(N-i) = N+1 by have := Finset.mem_range.mp hi;omega]
  have hp := partition_positive N hz
  have h' : 0 < 1-z := sub_pos.mpr hu
  rw [spin_ratio N hN z hz, ← Finset.sum_div, Finset.sum_congr rfl hn, ← slope_eq, ← hden]
  congr 1
  field_simp

private lemma scaled_gap (N : ℕ) (hN : 0 < N) :
    Tendsto (fun a => (1-spinCoherency N (exp (-(2*a)))) / exp (-(2*a)))
      atTop (𝓝 (4/(N:ℝ))) := by
  let g := fun z => 2*slope N z / (N*partitionSum N z)
  have hp : (N:ℝ) ≠ 0 := by positivity
  have h0 : slope N 0 = 1 := by
    obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
    simp [slope,Finset.sum_range_succ',pow_succ]
  have hc : ContinuousAt g 0 := by
    unfold g
    apply ContinuousAt.div
    · unfold slope
      fun_prop
    · unfold partitionSum
      fun_prop
    · rw [partition_at_zero,mul_one]
      exact hp
  have hlim := ((hc.tendsto.const_mul 2).sub (tendsto_id.mul (hc.tendsto.pow 2))).comp
    (exp_gap_limit (a := fun a : ℝ => a) tendsto_id)
  rw [show 2*g 0 - 0*g 0 ^ 2 = 4/(N:ℝ) by simp [g,h0,partition_at_zero];ring] at hlim
  apply hlim.congr'
  filter_upwards with a
  simp only [Function.comp_apply,id_eq,spin_ratio N hN _ (exp_pos _).le, g]
  rw [eq_div_iff (exp_pos _).ne']
  ring

/-- The correct leading deficit in Eq. (19) at fixed positive N. -/
public theorem coherency_first_order (N : ℕ) (hN : 0 < N) :
    Tendsto (fun a => (1-spinCoherency N (exp (-(2*a)))) / exp (-(2*a)))
      atTop (𝓝 (4/(N:ℝ))) := scaled_gap N hN

/-- The leading coefficient printed in Eq. (19) is incompatible with
its exact sum at every positive copy count. -/
public theorem eq19_coefficient_disagreement (N : ℕ) (hN : 0 < N) :
    ¬ Tendsto (fun a => (1-spinCoherency N (exp (-(2*a)))) / exp (-(2*a)))
      atTop (𝓝 (2/((N:ℝ)+1))) := by
  intro h
  have hh := tendsto_nhds_unique (scaled_gap N hN) h
  field_simp at hh
  linarith [Nat.cast_pos (α := ℝ) |>.mpr hN]

end
end QatlibQuantumMeasurement.Papers.OptSeqWeak18
