module

public import QatlibQuantumMeasurement.Papers.SelfTelep07.QubitSectors
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Exponential rate of the discarded sector

The logarithmic rate in the introduction is compatible with the
polynomial factor on p. 2. A constant factor, as in the literal big-O
on p. 1, would be stronger even for two qubits.
-/

open Filter Finset QatlibQuantumMeasurement.Papers.Toth10
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.SelfTelep07

/-- Discarded mass of the two-row protocol. -/
public noncomputable def rejected (p q : ℝ) (n : ℕ) : ℝ :=
  (symSubspaceProj n * schmidtTensor n p q).trace.re

private lemma bounds (p q : ℝ) (hq : 0 ≤ q) (hpq : q ≤ p) (hs : p + q = 1)
    (n : ℕ) (hn : 0 < n) :
    p^n ≤ rejected p q n ∧ rejected p q n ≤ ((n : ℝ)+1) * p^n := by
  obtain ⟨_, he, hu, _⟩ := qubit_success_after_eq2 n hn p q hq hpq hs
  have hp := hq.trans hpq
  refine ⟨?_, hu⟩
  unfold rejected
  rw [he]
  simpa using (single_le_sum (f := fun k : Fin (n+1) => p^(n-k.val) * q^k.val)
      (fun _ _ => by positivity) (mem_univ (0 : Fin (n+1))))

/-- Exact logarithmic exponent of the qubit protocol, with convergence
of its success mass to one whenever the state is entangled. -/
public theorem qubit_failure_rate (p q : ℝ) (hq : 0 < q) (hpq : q ≤ p) (hs : p + q = 1) :
    Tendsto (fun n : ℕ => 1 - rejected p q n) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => Real.log (rejected p q n) / n) atTop (𝓝 (Real.log p)) := by
  have hp := hq.trans_le hpq
  have hp' : p < 1 := by linarith
  constructor
  · have hu : Tendsto (fun n : ℕ => ((n:ℝ)+1) * p^n) atTop (𝓝 0) := by
      simpa only [add_mul, one_mul, add_zero] using
        (tendsto_self_mul_const_pow_of_lt_one hp.le hp').add (tendsto_pow_atTop_nhds_zero_of_lt_one hp.le hp')
    have h0 : Tendsto (rejected p q) atTop (𝓝 0) := by
      refine squeeze_zero' ?_ ?_ hu
      · filter_upwards [eventually_gt_atTop 0] with n hn
        exact (pow_nonneg hp.le _).trans (bounds p q hq.le hpq hs n hn).1
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact (bounds p q hq.le hpq hs n hn).2
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
  have hl : Tendsto (fun n : ℕ => Real.log n / (n : ℝ)) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hu := ((tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add hl).add
    (tendsto_const_nhds (x := Real.log p))
  rw [zero_add, zero_add] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with n hn
    have h := Real.log_le_log (pow_pos hp n) (bounds p q hq.le hpq hs n hn).1
    rw [Real.log_pow, mul_comm] at h
    exact (le_div_iff₀ (by positivity : 0 < (n : ℝ))).mpr h
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  obtain ⟨h1,h2⟩ := bounds p q hq.le hpq hs n hn
  have h3 : rejected p q n ≤ (2 * n : ℝ) * p^n :=
    h2.trans (mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hp.le _))
  have h := Real.log_le_log ((pow_pos hp n).trans_le h1) h3
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) hn0.ne', Real.log_pow] at h
  rw [div_le_iff₀ hn0]
  simpa only [add_mul, div_mul_cancel₀ _ hn0.ne', mul_comm (Real.log p)] using h

/-- At p=q=1/2 the discarded mass divided by p^n is n+1, unbounded.
This concerns the specific success mass (2), not all LOCC channels. -/
public theorem erratum_e002_balanced :
    Tendsto (fun n : ℕ => rejected (1/2) (1/2) n / (1/2)^n) atTop atTop := by
  have hl : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_mono (fun _ => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  apply hl.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  unfold rejected
  rw [(qubit_success_after_eq2 n hn (1/2) (1/2) (by norm_num) le_rfl (by norm_num)).2.1]
  have he (k : Fin (n+1)) : (1/2 : ℝ)^(n-k.val) * (1/2)^k.val = (1/2)^n := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  simp_rw [he]
  simp

end QatlibQuantumMeasurement.Papers.SelfTelep07
