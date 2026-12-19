module

public import QatlibQuantumMeasurement.Papers.RankModel12.ModelSelectionAndCholesky
public import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The stochastic upper bound following Eq. (22) of arXiv:1206.4032v1

Section 5 compares two- and three-rank fits to four-ion data. The extended
model provides a Wilks limit. The constrained likelihood ratio need only be
dominated by the extended one. This distinction matters at a rank boundary.
-/

open MeasureTheory Filter Topology

namespace QatlibQuantumMeasurement.Papers.RankModel12

/-- The upper-tail comparison and vanishing rank-three overfit probability in
§5, pp. 15–16. The premises on `W` are the tail form of the extended-model limit
(the paper uses χ² with 27 degrees of freedom). No limit law for the constrained
statistic, or uniform moment bound on either statistic, is assumed. -/
public theorem bic_overfit_probability_eq22
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω) [∀ n, IsProbabilityMeasure (μ n)]
    (L₂ L₃ Lₑ : ℕ → Ω → ℝ) (W : ℝ → ℝ)
    (hmax : ∀ n ω, L₃ n ω ≤ Lₑ n ω)
    (hlim : ∀ x : ℝ, Tendsto (fun n =>
      (μ n).real {ω | x ≤ 2 * (Lₑ n ω - L₂ n ω)}) atTop (𝓝 (W x)))
    (htail : Tendsto W atTop (𝓝 0)) :
    (∀ x b : ℝ, W x < b → ∀ᶠ n in atTop,
      (μ n).real {ω | x ≤ 2 * (L₃ n ω - L₂ n ω)} < b) ∧
    Tendsto (fun n => (μ n).real {ω |
      bic (L₃ n ω) (rankParamCount 16 3) ((n : ℝ) * 3 ^ 4) ≤
      bic (L₂ n ω) (rankParamCount 16 2) ((n : ℝ) * 3 ^ 4)}) atTop (𝓝 0) := by
  have hdom (x b : ℝ) (hb : W x < b) :
      ∀ᶠ n in atTop, (μ n).real {ω | x ≤ 2 * (L₃ n ω - L₂ n ω)} < b := by
    filter_upwards [(hlim x).eventually (gt_mem_nhds hb)] with n hn
    refine lt_of_le_of_lt (measureReal_mono (μ := μ n) ?_) hn
    intro ω hω
    change x ≤ 2 * (L₃ n ω - L₂ n ω) at hω
    change x ≤ 2 * (Lₑ n ω - L₂ n ω)
    linarith [hmax n ω]
  refine ⟨hdom, tendsto_order.2 ⟨?_, ?_⟩⟩
  · intro b hb
    exact Eventually.of_forall fun _ => hb.trans_le measureReal_nonneg
  · intro b hb
    obtain ⟨x, hx⟩ := (htail.eventually (gt_mem_nhds hb)).exists
    have hpen := (bic_aic_consistency_and_pearson_eq19_23.2.2.1
      (k := 4) (dp := 27) (C := 0) (by norm_num) le_rfl).1
    filter_upwards [hdom x b hx, hpen.eventually (eventually_ge_atTop x)] with n hn hpenalty
    refine lt_of_le_of_lt (measureReal_mono (μ := μ n) ?_) hn
    intro ω hω
    change bic _ _ _ ≤ bic _ _ _ at hω
    norm_num [bic, rankParamCount] at hω
    change x ≤ 2 * (L₃ n ω - L₂ n ω)
    change x ≤ 27 * Real.log ((n : ℝ) * 3 ^ 4) at hpenalty
    norm_num at hpenalty
    linarith

end QatlibQuantumMeasurement.Papers.RankModel12
