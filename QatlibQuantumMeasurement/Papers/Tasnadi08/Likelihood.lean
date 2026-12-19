module

public import QatlibQuantumMeasurement.Papers.Tasnadi08.SphereMoments
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Likelihood and precision of maximal qubit tomography

Equations (54)–(56) describe the likelihood of a fixed observed record.
A negative semidefinite Hessian need not be negative definite. This issue
is independent of the exact moments of the unrestricted estimator.
-/

open MeasureTheory Filter Topology

namespace QatlibQuantumMeasurement.Papers.Tasnadi08

local notation "V" => Fin 3 → ℝ
variable {N : ℕ}

/-- The local score along a line with positive likelihood factors. -/
public theorem score_eq55 (p v : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    HasDerivAt (fun t : ℝ => ∑ i, Real.log (p i + t * v i))
      (∑ i, v i / p i) 0 := by
  apply HasDerivAt.fun_sum
  intro i _
  simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (p i)).log
    (by simpa using (hp i).ne')

/-- Directional form of Eq. (56) and the exact strictness condition.
Here pᵢ is 1+r·nᵢ and vᵢ is the perturbation dotted with nᵢ. -/
public theorem hessian_eq56 (p v : Fin N → ℝ) (hp : ∀ i, 0 < p i) :
    HasDerivAt (fun t : ℝ => ∑ i, v i / (p i + t * v i))
      (-(∑ i, (v i / p i)^2)) 0 ∧
    (-(∑ i, (v i / p i)^2) < 0 ↔ ∃ i, v i ≠ 0) := by
  constructor
  · rw [← Finset.sum_neg_distrib]
    apply HasDerivAt.fun_sum
    intro i _
    have hd := (hasDerivAt_const (0 : ℝ) (v i)).div
      (((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (p i))
      (by simpa using (hp i).ne')
    simpa [div_pow,sq,← mul_div_mul_comm,neg_div,Pi.div_def] using hd
  · rw [neg_lt_zero]
    have he := Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ)
      (f := fun i => (v i / p i)^2) (fun i _ => sq_nonneg _)
    rw [lt_iff_le_and_ne]
    simp [Finset.sum_nonneg (s := Finset.univ) (f := fun i => (v i / p i)^2)
      (fun i _ => sq_nonneg _), Ne, eq_comm (a := (0 : ℝ)),he,(hp _).ne']

/-- Two antipodal observations, allowed by (54), have multiple
likelihood maximizers in the Bloch ball. This is a fixed-record
counterexample, without a claim about the measure of these records. -/
public theorem antipodal_mle :
    let L := fun r : V => sphereDensity r ![0,0,1] * sphereDensity r ![0,0,-1]
    ∃ a b : V, (∑ i, a i ^ 2) ≤ 1 ∧ (∑ i, b i ^ 2) ≤ 1 ∧ a ≠ b ∧
      ∀ r, L r ≤ L a ∧ L r ≤ L b := by
  intro L
  have h (r : V) : L r = 1 - (r 2)^2 := by
    simp [L,sphereDensity,Fin.sum_univ_three]
    ring
  refine ⟨0,![1/2,0,0],by simp,by norm_num [Fin.sum_univ_three],?_,fun r => ?_⟩
  · intro e
    have := congrFun e 0
    norm_num at this
  · simp only [h]
    simp
    exact sq_nonneg _

/-- The comparison of Eq. (62) with the two known variance formulas
(40) and (18) summarized in Table I. -/
public theorem variance_comparison (hN : 0 < N) {r : V} (hr : ∑ i, r i^2 ≤ 1) :
    let s := ∑ i, r i^2
    let Vmax := ((∫ x, (∑ i, estimator N x i ^ 2) ∂(sampleMeasure N r)) -
        ∑ i, (∫ x, estimator N x i ∂(sampleMeasure N r)) ^ 2) / 2
    Vmax = (9-s)/(2*N) ∧ Vmax - (9-3*s)/(2*N) = s/N ∧
      (s = 1 → Vmax = 4/3 * ((9-3*s)/(2*N))) := by
  dsimp only
  rw [sampleMeasure_estimator_variance _ hN hr]
  have hn : (N : ℝ) ≠ 0 := by positivity
  refine ⟨rfl,?_,fun h => ?_⟩
  · field_simp; ring
  · rw [h]; ring

/-- The continuous estimator has the inverse-sample-size variance in
Table I, including the pure-state boundary. -/
public theorem variance_scaled_limit {r : V} (hr : ∑ i, r i ^ 2 ≤ 1) :
    Tendsto (fun n : ℕ => (n : ℝ) *
      (((∫ x, (∑ i, estimator n x i ^ 2) ∂(sampleMeasure n r)) -
        ∑ i, (∫ x, estimator n x i ∂(sampleMeasure n r)) ^ 2) / 2)) atTop
      (𝓝 ((9-∑ i, r i^2)/2)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  rw [sampleMeasure_estimator_variance _ hn hr]
  field_simp

end QatlibQuantumMeasurement.Papers.Tasnadi08
