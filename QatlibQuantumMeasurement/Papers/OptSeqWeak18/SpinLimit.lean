module

public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Spectral concentration in Eq. (9)

Order the spin levels from the extremal one selected by the sign.
The gap between neighboring magnetic quantum numbers is one.
A common exponential factor cancels in normalization. The theorem
allows the projectors to vary along a converging measurement frame.
-/

open Real Filter Topology

namespace QatlibQuantumMeasurement.Papers.OptSeqWeak18

noncomputable section

def partitionSum (N : ℕ) (z : ℝ) := ∑ k ∈ Finset.range (N+1), z^k

theorem partition_at_zero (N : ℕ) : partitionSum N 0 = 1 := by
  simp [partitionSum, Finset.sum_range_succ', pow_succ]

theorem partition_positive (N : ℕ) {z : ℝ} (hz : 0 ≤ z) : 0 < partitionSum N z := by
  refine Finset.sum_pos' (fun i _ => pow_nonneg hz i) ⟨0,by simp,by simp⟩

/-- The normalized exponentials in (9) form a finite geometric law.
The positive amplitude is the magnitude of the signed spin exponent. -/
theorem spin_fraction (N k : ℕ) (a : ℝ) :
    exp (2*a*((N:ℝ)/2-k)) /
      (∑ j ∈ Finset.range (N+1), exp (2*a*((N:ℝ)/2-j))) =
      exp (-(2*a))^k / partitionSum N (exp (-(2*a))) := by
  have he (j : ℕ) : exp (2*a*((N:ℝ)/2-j)) = exp (a*N)*exp (-(2*a))^j := by
    rw [← exp_nat_mul, ← exp_add]
    congr 1
    ring
  simp only [he, ← Finset.mul_sum, partitionSum]
  exact mul_div_mul_left _ _ (exp_pos _).ne'

/-- Scaled effect with N+1 spectral projections. -/
def spinEffect {ι : Type*} (N : ℕ) (a : ℝ) (P : ℕ → Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  ∑ k ∈ Finset.range (N+1),
    (exp (2*a*((N:ℝ)/2-k)) /
      (∑ j ∈ Finset.range (N+1), exp (2*a*((N:ℝ)/2-j)))) • P k

theorem exp_gap_limit {α : Type*} {l : Filter α} {a : α → ℝ} (ha : Tendsto a l atTop) :
    Tendsto (fun t => exp (-(2*a t))) l (𝓝 0) := by
  simp_rw [exp_neg]
  exact tendsto_inv_atTop_zero.comp (Real.tendsto_exp_atTop.comp
    (ha.const_mul_atTop (by norm_num : (0:ℝ) < 2)))

/-- Eq. (9) after normalization. The direction may vary, but the
spectral projections must converge in the selected frame. -/
theorem spin_extremal_limit {ι α : Type*} {l : Filter α} {a : α → ℝ}
    (ha : Tendsto a l atTop) (N : ℕ)
    (P : α → ℕ → Matrix ι ι ℂ) (Q : ℕ → Matrix ι ι ℂ)
    (hp : ∀ k ≤ N, Tendsto (fun t => P t k) l (𝓝 (Q k))) :
    Tendsto (fun t => spinEffect N (a t) (P t)) l (𝓝 (Q 0)) := by
  have hz := exp_gap_limit ha
  have hd : Tendsto (fun t => partitionSum N (exp (-(2*a t)))) l (𝓝 1) := by
    rw [← partition_at_zero N]
    exact (show Continuous (partitionSum N) by unfold partitionSum;fun_prop).continuousAt.tendsto.comp hz
  have hm (i : ℕ) (hi : i ∈ Finset.range (N+1)) :
      Tendsto (fun t => (exp (-(2*a t))^i / partitionSum N (exp (-(2*a t)))) • P t i)
        l (𝓝 (((0:ℝ)^i / 1) • Q i)) :=
    ((hz.pow i).div hd one_ne_zero).smul (hp i (Nat.le_of_lt_succ (Finset.mem_range.mp hi)))
  have h := tendsto_finsetSum (Finset.range (N+1)) hm
  simp only [div_one, Finset.sum_range_succ', pow_succ, mul_zero, zero_smul, Finset.sum_const_zero,
    pow_zero,one_smul,zero_add] at h
  simp only [spinEffect, spin_fraction]
  simpa only [Finset.sum_range_succ', pow_succ, pow_zero] using h

end
end QatlibQuantumMeasurement.Papers.OptSeqWeak18
