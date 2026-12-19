module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumMeasurement.Papers.ChrRenner12.ConfidenceRegions
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Appendix D, balanced qubit data

Put z = cos θ. For m occurrences of each basis outcome the posterior
is proportional to (1-z²)^m with respect to dz. A degree-two zonal
harmonic normalized to one at the pole is (3z²-1)/2.
-/

open Filter MeasureTheory Topology

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

/-- Fixed-degree limit for the factorial coefficients displayed on p. 22. -/
public theorem holevo_fixed_degree (l : ℕ) :
    Tendsto (fun n : ℕ => ((n.factorial * (n+1).factorial : ℕ) : ℝ) /
      (((n-l).factorial * (n+l+1).factorial : ℕ) : ℝ)) atTop (𝓝 1) := by
  have h := tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have ht := (tendsto_const_nhds (x := (1:ℝ))).sub
    ((tendsto_const_nhds (x := ((l*(l+1):ℕ):ℝ))).div_atTop h)
  rw [sub_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' ht tendsto_const_nhds
    ((eventually_ge_atTop l).mono fun _ hn => (qubit_holevo_fourier_coeff_bounds_cor5 hn).1)
    ((eventually_ge_atTop l).mono fun _ hn => (qubit_holevo_fourier_coeff_bounds_cor5 hn).2)

/-- Exact normalized degree-two moment at equal frequencies. -/
public theorem balanced_zonal_two (m : ℕ) :
    (∫ z : ℝ in -1..1, (1-z^2)^m * ((3*z^2-1)/2)) /
      (∫ z : ℝ in -1..1, (1-z^2)^m) = -(m : ℝ) / (2*m+3) := by
  let f (z : ℝ) := (1-z^2)^m
  let g (z : ℝ) := f z * ((3*z^2-1)/2)
  have hf : Continuous f := by unfold f; fun_prop
  have hg : Continuous g := by unfold g; fun_prop
  have hpos : 0 < ∫ z in (-1:ℝ)..1, f z := by
    apply intervalIntegral.intervalIntegral_pos_of_pos_on (hf.intervalIntegrable _ _) _ (by norm_num)
    intro z hz
    exact pow_pos (by nlinarith [hz.1,hz.2,mul_pos (sub_pos.mpr hz.1) (sub_pos.mpr hz.2)]) _
  have hd (z : ℝ) : HasDerivAt (fun t : ℝ => 3 * (t * (1-t^2)^(m+1)))
      (((-2:ℝ)*m) * f z - (2*(2*(m:ℝ)+3)) * g z) z := by
    have h := (hasDerivAt_id' z).mul
      (((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id' z).pow 2)).pow (m+1))
    convert h.const_mul 3 using 1
    simp [f,g,pow_succ]
    ring
  have hc : Continuous (fun z => ((-2:ℝ)*m) * f z - (2*(2*(m:ℝ)+3)) * g z) := by fun_prop
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun z _ => hd z) (hc.intervalIntegrable (-1) 1)
  rw [intervalIntegral.integral_sub (f := fun z => ((-2:ℝ)*m) * f z) (g := fun z => (2*(2*(m:ℝ)+3)) * g z)
    (by exact (continuous_const.mul hf).intervalIntegrable _ _)
    (by exact (continuous_const.mul hg).intervalIntegrable _ _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
  norm_num [pow_succ] at h
  change (∫ z in (-1:ℝ)..1, g z) / (∫ z in (-1:ℝ)..1, f z) = _
  field_simp
  linarith

/-- At n=4 the finite product printed on p. 23 disagrees with the
normalized second moment. Here the prefactor is the equatorial value. -/
public theorem balanced_product_disagreement :
    (∫ z : ℝ in -1..1, (1-z^2)^2 * ((3*z^2-1)/2)) /
      (∫ z : ℝ in -1..1, (1-z^2)^2) = -2/7 ∧
    (-1/2:ℝ) * (∏ i ∈ Finset.Icc (1:ℕ) 2, (1-(2-(i:ℝ))/(4+2+i))) = -3/7 ∧
    (-2/7:ℝ) ≠ -3/7 := by
  rw [balanced_zonal_two, show Finset.Icc (1:ℕ) 2 = ({1,2} : Finset ℕ) by decide]
  norm_num

/-- The printed finite product still tends to one for every fixed degree,
and the actual normalized second moment tends to the equatorial value. -/
public theorem balanced_fixed_degree (l : ℕ) :
    Tendsto (fun n : ℕ => ∏ i ∈ Finset.Icc 1 l,
      (1 - ((l:ℝ)-i)/((n:ℝ)+2+i))) atTop (𝓝 1) ∧
    Tendsto (fun m : ℕ => (∫ z : ℝ in -1..1, (1-z^2)^m * ((3*z^2-1)/2)) /
      (∫ z : ℝ in -1..1, (1-z^2)^m)) atTop (𝓝 (-1/2)) := by
  constructor
  · have ht (i : ℕ) : Tendsto (fun n : ℕ => (1 - ((l:ℝ)-i)/((n:ℝ)+2+i))) atTop (𝓝 1) := by
      have h := tendsto_atTop_add_const_right atTop (i:ℝ)
        (tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop)
      simpa only [sub_zero] using ((tendsto_const_nhds (x := (1:ℝ))).sub
        ((tendsto_const_nhds (x := (l:ℝ)-i)).div_atTop h))
    simpa using (tendsto_finsetProd (Finset.Icc 1 l) (fun i _ => ht i))
  · simp_rw [balanced_zonal_two]
    have ht := tendsto_atTop_add_const_right atTop (3:ℝ)
      (tendsto_natCast_atTop_atTop.const_mul_atTop (by norm_num : (0:ℝ) < 2))
    have h := (tendsto_const_nhds (x := (-1/2:ℝ))).add
      ((tendsto_const_nhds (x := (3/2:ℝ))).div_atTop ht)
    rw [add_zero] at h
    apply h.congr'
    filter_upwards with n
    field_simp
    ring

end QatlibQuantumMeasurement.Papers.ChrRenner12
