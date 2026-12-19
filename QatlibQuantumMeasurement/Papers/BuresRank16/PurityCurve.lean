module

public import QatlibQuantumMeasurement.Papers.BuresRank16.MainResults.RankChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# Example 1 at every base point, and the regularized Example 3
-/

open Matrix Filter Topology Real
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.MixedFidelity.FidelityMetric

namespace QatlibQuantumMeasurement.Papers.BuresRank16

open MainResults

private theorem aligned (f : ℝ → ℝ) (hf : Continuous f) (x : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, 0 ≤ f x * f (x+t) := by
  by_cases h : f x = 0
  · simp [h]
  have hc : Continuous (fun t => f x*f (x+t)) := by fun_prop
  have hp : 0 < f x * f (x + 0) := by rw [add_zero]; exact mul_self_pos.mpr h
  exact ((hc.tendsto 0).eventually (lt_mem_nhds hp)).mono fun _ hh => le_of_lt hh

/-- Eq. (11), including all zeros of sine or cosine. -/
public theorem bures_at (x : ℝ) :
    Tendsto (fun t => 4 * (buresDistanceSquared x (x+t)/t^2)) (𝓝[≠] 0) (𝓝 4) := by
  have hc : ∀ᶠ t : ℝ in 𝓝 0, 0 < cos t :=
    ContinuousAt.eventually_lt continuousAt_const continuous_cos.continuousAt (by simp)
  apply four_bures_quotient_tendsto.congr'
  filter_upwards [(aligned sin continuous_sin x).filter_mono nhdsWithin_le_nhds,
    (aligned cos continuous_cos x).filter_mono nhdsWithin_le_nhds,
    hc.filter_mono nhdsWithin_le_nhds] with t hs ht hp
  rw [buresQuotient,bures_distance_squared_zero,buresDistanceSquared,purity_root_fidelity,
    abs_of_nonneg hs,abs_of_nonneg ht,abs_of_pos hp]
  have he := Real.cos_sub (x+t) x
  rw [add_sub_cancel_left] at he
  linear_combination (-8/t^2)*he

open scoped Matrix.Norms.Elementwise in
private theorem deriv_at (x : ℝ) :
    deriv purityDensity x = diagonal ![(sin (2*x):ℂ),-(sin (2*x):ℂ)] := by
  have hs : HasDerivAt (fun t : ℝ => Complex.sin (t:ℂ)^2) (sin (2*x):ℂ) x := by
    simpa [sin_two_mul] using HasDerivAt.ofReal_comp ((hasDerivAt_sin x).pow 2)
  have hc : HasDerivAt (fun t : ℝ => Complex.cos (t:ℂ)^2) (-(sin (2*x):ℂ)) x := by
    convert HasDerivAt.ofReal_comp ((hasDerivAt_cos x).pow 2) using 1
    · ext t; simp
    · simp [sin_two_mul];ring
  suffices h : HasDerivAt purityDensity (diagonal ![(sin (2*x):ℂ),-(sin (2*x):ℂ)]) x from h.deriv
  change HasDerivAt (fun t => fun i j : Fin 2 => purityDensity t i j)
    (fun i j => diagonal ![(sin (2*x):ℂ),-(sin (2*x):ℂ)] i j) x
  apply hasDerivAt_pi.mpr
  intro i
  apply hasDerivAt_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> simp [purityDensity,diagDensity,populations] <;>
    first | simpa using hs | simpa using hc | exact hasDerivAt_const x (0:ℂ)

/-- The ordinary spectral formula is zero precisely at the rank-one
points, Eq. (12). -/
public theorem fisher_at (x : ℝ) : spectralQFI x = if sin x = 0 ∨ cos x = 0 then 0 else 4 := by
  by_cases hs : sin x = 0
  · simp [spectralQFI,deriv_at,sin_two_mul,hs]
  by_cases hc : cos x = 0
  · simp [spectralQFI,deriv_at,sin_two_mul,hc]
  have h₁ := sq_pos_of_ne_zero hs
  have h₂ := sq_pos_of_ne_zero hc
  simp [-Complex.ofReal_sin,-Complex.ofReal_cos,spectralQFI,deriv_at,sin_two_mul,populations,diagonal_apply,hs,hc,
    add_pos h₁ h₁,add_pos h₂ h₂,Complex.mul_re,Complex.mul_im]
  field_simp
  rw [add_comm (cos x ^ 2),sin_sq_add_cos_sq]
  ring

/-- Information of the regularized model (26) with ν held fixed.
The numerator is the squared derivative of the first population. -/
public theorem regularized_formula (ε ν : ℝ) (hν : 0 < ν) (h1 : ν < 1) :
    let q := fun t => (1-ν)*sin t^2 + ν/2
    (deriv q ε)^2/q ε + (deriv q ε)^2/(1-q ε) =
      4*(1-ν)^2*sin (2*ε)^2/(1-(1-ν)^2*cos (2*ε)^2) := by
  intro q
  have he : deriv q ε = (1-ν)*sin (2*ε) := by
    simp [q,sin_two_mul]
  have hq : 0 < q ε := by unfold q; positivity
  have hq' : 0 < 1-q ε := by
    unfold q
    nlinarith [mul_nonneg (sub_nonneg.mpr h1.le) (sq_nonneg (cos ε)),sin_sq_add_cos_sq ε]
  have hd : 1-(1-ν)^2*cos (2*ε)^2 = 4*q ε*(1-q ε) := by
    rw [cos_two_mul_eq_one_sub]
    unfold q
    ring
  rw [he,hd]
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.BuresRank16
