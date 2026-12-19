module

public import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Real

/-!
# Probability step in Observation 3

Each Zᵢ is the squared projection of the i-th column on the support.
Starting with the stated approximate-design moment estimate, apply
Markov to the actual random variables and take the union over all d
columns. The law may be continuous. The columns of the unitary do not
have to be independent.
-/

open MeasureTheory Finset

namespace QatlibQuantumMeasurement.Papers.CSQST10

/-- With ε=1/dᵏ, the probability that at least one column exceeds the
incoherence threshold of Observation 3 is at most 1/d. -/
public theorem support_probability_obs3 {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] {d r k : ℕ} (hd : 1 ≤ d) (hr : 1 ≤ r) (hk : 2 ≤ k)
    (Z : Fin d → Ω → ℝ) (hn : ∀ i ω, 0 ≤ Z i ω)
    (hi : ∀ i, Integrable (fun ω => Z i ω ^ k) μ)
    (hb : ∀ i, (∫ ω, Z i ω ^ k ∂μ) ≤
      (r:ℝ)^k / ((d+k-1).choose k : ℝ) + (1/(d:ℝ)^k) * Real.sqrt ((r:ℝ)^k)) :
    let t := (r * (k:ℝ) / d) * (d:ℝ)^((2:ℝ)/k)
    μ.real {ω | ∃ i, t < Z i ω} ≤ 1 / (d:ℝ) := by
  intro t
  have ht : 0 < t := by unfold t; positivity
  let B := (r:ℝ)^k / ((d+k-1).choose k : ℝ) + (1/(d:ℝ)^k) * Real.sqrt ((r:ℝ)^k)
  let E := fun i => {ω | t^k ≤ Z i ω ^ k}
  have he (i : Fin d) : μ.real (E i) ≤ B / t^k := by
    rw [le_div_iff₀' (pow_pos ht k)]
    exact (mul_meas_ge_le_integral_of_nonneg
      (ae_of_all μ fun ω => pow_nonneg (hn i ω) k) (hi i) _).trans (hb i)
  have hsub : {ω | ∃ i, t < Z i ω} ⊆ ⋃ i, E i := by
    rintro ω ⟨i,h⟩
    exact Set.mem_iUnion.mpr ⟨i,pow_le_pow_left₀ ht.le h.le k⟩
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le E).trans ?_)
  calc
    _ ≤ ∑ _ : Fin d, B / t^k := sum_le_sum fun i _ => he i
    _ = d * (B/t^k) := by simp
    _ ≤ _ := (obs3_markov_and_union_bound hd hr (by omega : 1 ≤ k)
      (obs3_kth_moment_bound hd hr hk)).2

end QatlibQuantumMeasurement.Papers.CSQST10
