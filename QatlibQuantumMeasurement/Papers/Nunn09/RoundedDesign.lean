module

public import QatlibQuantumMeasurement.Papers.Nunn09.MinimalOEDAndAveraging
public import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Fin

/-!
# Raw count moments and the relaxed design

Equations (14)–(16), (20)–(21) of arXiv:0911.4310v1. Independent
configurations have zero covariance, yet their raw second moment is
the product of the means. The missing term drops out after summing the
scores over outcomes. We also treat the nearest-integer prescription
on p. 4 in terms of relative counts, allowing the rounding errors of
distinct configurations to differ.
-/

open Filter Topology

namespace QatlibQuantumMeasurement.Papers.Nunn09

/-- One trial in each of two independent fair binary configurations.
For distinct configurations (15) sets this quantity to zero. -/
public theorem erratum_e003_counts :
    let count := fun i : Fin 2 => if i = 0 then (1 : ℝ) else 0
    let raw := ∑ i : Fin 2, ∑ j : Fin 2, (1/4 : ℝ) * count i * count j
    raw = 1/4 ∧ raw ≠ 0 := by
  norm_num [Fin.sum_univ_two]

/-- Equation (16) starting with the *raw* second moments of independent
multinomial blocks, including the nonzero cross-configuration means. -/
public theorem fisher_independent_eq16 {Α Γ : Type*} [Fintype Α] [Fintype Γ] [DecidableEq Α]
    [DecidableEq Γ] {d : ℕ} (Ntot : ℝ) (N : Γ → ℝ) (p : Α → Γ → ℝ) (a : Α → Γ → Fin d → ℝ)
    (hp : ∀ α γ, p α γ ≠ 0) (ha : ∀ γ i, ∑ α : Α, a α γ i = 0) (i j : Fin d) :
    (1 / Ntot) *
      ∑ γ : Γ, ∑ δ : Γ, ∑ α : Α, ∑ β : Α,
        ((if γ = δ then N γ * (N γ - 1) * p α γ * p β δ +
            (if α = β then N γ * p α γ else 0) else N γ * p α γ * (N δ * p β δ)) /
              (p α γ * p β δ)) * (a α γ i * a β δ j) =
    (1 / Ntot) * ∑ γ : Γ, ∑ α : Α, (N γ / p α γ) * (a α γ i * a α γ j) := by
  rw [← multinomial_fisher_reduction Ntot N p a hp ha i j]
  congr 1
  refine Finset.sum_congr rfl fun γ _ => Finset.sum_congr rfl fun δ _ => ?_
  by_cases h : γ = δ
  · simp [h]
  simp only [h, ↓reduceIte, zero_div, zero_mul, Finset.sum_const_zero]
  refine Finset.sum_eq_zero fun α _ => ?_
  trans (N γ * N δ * a α γ i) * ∑ β : Α, a β δ j
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun β _ => ?_
    field_simp [hp α γ, hp β δ]
  rw [ha, mul_zero]

/-- The nearest integer design (20) recovers each prescribed fraction
in the large-sample limit. The error is at most 1/(2N) for N > 0. -/
public theorem rounded_weight_eq20 (w : ℝ) :
    (∀ N : ℕ, 0 < N → |(round (N * w) : ℝ) / N - w| ≤ (1/2 : ℝ) / N) ∧
    Tendsto (fun N : ℕ => (round (N * w) : ℝ) / N) atTop (𝓝 w) := by
  have h (N : ℕ) (hn : 0 < N) :
      |(round (N * w) : ℝ) / N - w| ≤ (1/2 : ℝ) / N := by
    have hn' : (0 : ℝ) < N := by exact_mod_cast hn
    rw [abs_sub_comm, sub_div' hn'.ne', abs_div, abs_of_pos hn', mul_comm w]
    exact div_le_div_of_nonneg_right (abs_sub_round _) hn'.le
  refine ⟨h, tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
      (tendsto_const_div_atTop_nhds_zero_nat (1/2 : ℝ)))⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [Real.norm_eq_abs]
  exact h N hN

/-- Substitution into (16) yields exactly the relaxed Fisher entry (21)
in the limit, for each pair of coordinates. -/
public theorem rounded_fisher_eq21 {Α Γ : Type*} [Fintype Α] [Fintype Γ] {d : ℕ}
    (w : Γ → ℝ) (p : Α → Γ → ℝ) (a : Α → Γ → Fin d → ℝ) (i j : Fin d) :
    Tendsto (fun N : ℕ => ∑ γ : Γ, ∑ α : Α,
      ((round (N * w γ) : ℝ) / N / p α γ) * (a α γ i * a α γ j)) atTop
      (𝓝 (∑ γ : Γ, ∑ α : Α, (w γ / p α γ) * (a α γ i * a α γ j))) := by
  refine tendsto_finsetSum _ fun γ _ => tendsto_finsetSum _ fun α _ => ?_
  exact ((rounded_weight_eq20 _).2.div_const _).mul_const _

end QatlibQuantumMeasurement.Papers.Nunn09
