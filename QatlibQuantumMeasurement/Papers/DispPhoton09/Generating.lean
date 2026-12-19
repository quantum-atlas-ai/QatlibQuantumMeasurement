module

public import QatlibQuantumMeasurement.Papers.DispPhoton09.InfiniteToeplitzAndReconstruction
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.IteratedFDeriv
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Calculus.Deriv.Polynomial

/-!
# Coefficient extraction from the generating distribution

Equation (4) and Lemma 4 of arXiv:0910.3571v1. The boundedness of the
displaced number probabilities suffices on the open complex unit disk.
-/

open Filter Topology Polynomial FormalMultilinearSeries

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

noncomputable section

/-- The λ-distribution at a fixed phase-space point. -/
@[expose] public def generating (G : ℕ → ℂ) (z : ℂ) := (1-z) * ∑' k, G k * z^k

/-- The bounded generating series converges absolutely for |λ|<1 and
recovers the original number distribution by differentiation at zero. -/
public theorem extraction (G : ℕ → ℂ) (h : ∀ k, ‖G k‖ ≤ 1) (s : ℕ) :
    (∀ z : ℂ, ‖z‖ < 1 → Summable (fun k => ‖G k * z^k‖)) ∧
    iteratedDeriv s (fun z => (1-z)⁻¹ * generating G z) 0 / (s.factorial:ℂ) = G s := by
  have hs (z : ℂ) (hz : ‖z‖ < 1) : Summable (fun k => ‖G k * z^k‖) := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (summable_geometric_of_lt_one (norm_nonneg _) hz)
    rw [norm_mul,norm_pow]
    exact mul_le_of_le_one_left (by positivity) (h k)
  have hp : HasFPowerSeriesOnBall (fun z => (1-z)⁻¹ * generating G z)
      (ofScalars ℂ G) 0 1 := by
    refine ⟨?_,one_pos,?_⟩
    · simpa using (ofScalars ℂ G).le_radius_of_bound 1 (r:=1)
        (fun k => by simpa [ofScalars_norm] using h k)
    · intro z hz
      have ht : ‖z‖ < 1 := by
        rw [Metric.mem_eball,edist_dist,dist_zero_right,← ENNReal.ofReal_one] at hz
        exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mp hz
      have hn : 1-z ≠ 0 := sub_ne_zero.mpr (by intro he;rw [← he,norm_one] at ht;exact lt_irrefl _ ht)
      simp only [ofScalars_apply_eq,smul_eq_mul,zero_add,generating,inv_mul_cancel_left₀ hn]
      exact (hs z ht).of_norm.hasSum
  refine ⟨hs,?_⟩
  rw [iteratedDeriv_eq_iteratedFDeriv,hp.iteratedFDeriv_eq_sum_of_completeSpace]
  simp [Fintype.card_perm,Nat.factorial_ne_zero]

/-- The derivative form of a polynomial coefficient, used for the
scaled variable x in both parities of Section 4.3. -/
public theorem polynomial_derivative {𝕜 : Type*} [NontriviallyNormedField 𝕜]
    (P : Polynomial 𝕜) (k : ℕ) :
    iteratedDeriv k (fun t => P.eval t) 0 = (k.factorial:𝕜) * P.coeff k := by
  have he (m : ℕ) : iteratedDeriv m (fun t => P.eval t) =
      (fun t => ((Polynomial.derivative^[m]) P).eval t) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
      exact funext fun _ => Polynomial.deriv _
  simp only [he,← coeff_zero_eq_eval_zero,coeff_iterate_derivative]
  simp [Nat.descFactorial_self]

/-- Lemma 4(b), with the zero terms outside q ≤ k ≤ p+q retained
inside the finite range. -/
public theorem exponential_term (s p q : ℕ) (x : ℝ) :
    iteratedDeriv s (fun t : ℝ => (1-t)^p * t^q * Real.exp (x*t)) 0 / (s.factorial:ℝ) =
      ∑ k ∈ Finset.range (s+1), if q ≤ k ∧ k ≤ p+q then
        (-1:ℝ)^(k-q) * (p.choose (k-q):ℝ) * x^(s-k) / ((s-k).factorial:ℝ) else 0 := by
  let P : Polynomial ℝ := (1-X)^p * X^q
  have hh : (fun t : ℝ => (1-t)^p*t^q) = fun t => P.eval t := by ext;simp [P]
  let f := fun t : ℝ => (1-t)^p*t^q
  let g := fun t : ℝ => Real.exp (x*t)
  have hf : ContDiffAt ℝ s f 0 := by unfold f;fun_prop
  have hg : ContDiffAt ℝ s g 0 := by unfold g;fun_prop
  change iteratedDeriv s (f*g) 0 / _ = _
  rw [iteratedDeriv_mul hf hg,Finset.sum_div]
  refine Finset.sum_congr rfl fun k hk => ?_
  unfold f g
  rw [hh,polynomial_derivative,iteratedDeriv_exp_const_mul,Nat.cast_choose _
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk))]
  simp only [P,lemma4a_maclaurin_coeff,mul_zero,Real.exp_zero,mul_one]
  split
  · field_simp [Nat.factorial_ne_zero]
  · ring

end
end QatlibQuantumMeasurement.Papers.DispPhoton09
