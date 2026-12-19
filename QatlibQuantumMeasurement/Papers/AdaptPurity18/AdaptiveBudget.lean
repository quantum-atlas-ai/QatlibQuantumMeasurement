module

public import QatlibQuantumMeasurement.Papers.AdaptPurity18.PurityAdaptiveTomography
public import QatlibQuantumMeasurement.Papers.AdaptPurity18.LocalRisk
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Copy counts and local risk in Eqs. (22)–(35)

The pilot impurity is a model parameter. The count substitutions do
not assume that a noisy estimated direction is an exact eigenbasis.
-/

open Filter Topology Real

namespace QatlibQuantumMeasurement.Papers.AdaptPurity18

/-- Scaled mean infidelities converge to the two constants of the
aligned, linearized estimators. In the second limit N=3m. -/
public theorem aligned_risk_limits :
    Tendsto (fun n : ℕ => (n:ℝ) *
      (12 * 3 * localMoment n ![1/3,2/3] ![2/3,-1/3] (1/2) / 4))
      atTop (𝓝 (1/2)) ∧
    Tendsto (fun m : ℕ => (3*m:ℝ) *
      (2 * localMoment m ![1/2,1/2] ![1,-1] (2/3) / 4)) atTop (𝓝 (2/3)) := by
  constructor
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [aligned_sic_eq22 n hn]
    field_simp
  · apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [aligned_mub_eq23 n hn]
    field_simp

/-- Exact turning condition in the effective squared radius of (20)–(21).
For small impurity its leading term is 2/λ. -/
public theorem effective_turn (l N : ℝ) (hl : 0 < l) (hu : l < 1) (hn : 0 < N) :
    effSq (1-2*l) N ≤ 1 ↔ 1 + 2/(l*(1-l)) ≤ N := by
  unfold effSq
  have h : 0 < 1-l := by linarith
  rw [← le_sub_iff_add_le', div_le_iff₀ hn, ← le_sub_iff_add_le', div_le_iff₀ (by positivity)]
  constructor <;> intro he <;> linarith

/-- Substituting the two half budgets in the four branches (27)–(30)
gives (31)–(34), conditional on the pilot-error model on p. 8. -/
public theorem half_budget (l β γ : ℝ) (N : ℝ) (hn : 0 < N) :
    let n := N/2
    n+n = N ∧
    (l+β/n)+1/(2*n) = l+(2*β+1)/N ∧ 2/n = 4/N ∧
    (l+γ/n)+2/(3*n) = l+(2*γ+4/3)/N ∧ 3/(2*n) = 3/N := by
  intro n
  unfold n
  refine ⟨?_,?_,?_,?_,?_⟩ <;> field_simp <;> ring

/-- Eq. (35), with the rare-cell probability λ/2. The strict
inequality excludes the exactly pure case λ=0. -/
public theorem rare_cell_eq35 (l N : ℝ) (hl : 0 < l) (hu : l ≤ 1/2) (hn : 0 < N) :
    l/2 < √((l/2)*(1-l/2)/N) ↔ l < 2/(N+1) := by
  have hh : 0 ≤ (l/2)*(1-l/2)/N := div_nonneg
    (mul_nonneg (by positivity) (by linarith)) hn.le
  rw [← sq_lt_sq₀ (by positivity) (sqrt_nonneg _),sq_sqrt hh,
    lt_div_iff₀ hn,lt_div_iff₀ (by positivity)]
  constructor
  · intro h
    apply lt_of_mul_lt_mul_left _ hl.le
    linarith
  · intro h
    linarith [mul_lt_mul_of_pos_left h hl]

end QatlibQuantumMeasurement.Papers.AdaptPurity18
