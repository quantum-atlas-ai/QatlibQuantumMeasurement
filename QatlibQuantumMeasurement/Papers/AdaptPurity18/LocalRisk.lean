module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Local aligned-pure-state risks in Eqs. (17)–(23)

The probability sum is over actual independent finite samples. The
estimator is the local approximation of the paper. For the SIC, the
three nonzero cells are exchangeable and each has probability 1/3.
For the three Pauli settings the two transverse measurements are fair
signs and the aligned one is deterministic.
-/

namespace QatlibQuantumMeasurement.Papers.AdaptPurity18

variable {Ω : Type*} [Fintype Ω]

private theorem centered_square (p x : Ω → ℝ) (v : ℝ)
    (hp : ∑ i, p i = 1) (hx : ∑ i, p i*x i = 0) (hv : ∑ i, p i*(x i)^2 = v)
    (n : ℕ) (t : ℝ) :
    ∑ s : Fin n → Ω, (∏ k, p (s k)) * (t + ∑ k, x (s k))^2 = t^2 + n*v := by
  classical
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    have step (i : Ω) :
        ∑ s : Fin n → Ω, p i * (∏ k, p (s k)) * (t+(x i + ∑ k, x (s k)))^2 =
        (p i * (t^2+n*v) + (2*t)*(p i*x i)) + p i*(x i)^2 := by
      simp_rw [← add_assoc t (x i), mul_assoc (p i)]
      rw [← Finset.mul_sum, ih]
      ring
    simp only [step, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp,hx,hv]
    push_cast
    ring

/-- Quadratic risk of a linearized marginal from n observations. -/
noncomputable def localMoment (n : ℕ) (p x : Ω → ℝ) (s : ℝ) : ℝ :=
  ∑ a : Fin n → Ω, (∏ k, p (a k)) * (s * (∑ k, x (a k)) / n)^2

private theorem localMoment_eq (p x : Ω → ℝ) (v : ℝ)
    (hp : ∑ i, p i = 1) (hx : ∑ i, p i*x i = 0) (hv : ∑ i, p i*(x i)^2 = v)
    (n : ℕ) (hn : 0 < n) (s : ℝ) : localMoment n p x s = s^2*v/n := by
  classical
  have h := centered_square p x v hp hx hv n 0
  simp only [zero_add, zero_pow (show 2 ≠ 0 by decide)] at h
  calc
    _ = (s^2/(n:ℝ)^2) * (∑ a : Fin n → Ω, (∏ k, p (a k)) * (∑ k, x (a k))^2) := by
      unfold localMoment
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by rw [h];field_simp

/-- The SIC compression slope in (17) at a nonzero ideal frequency. -/
theorem sic_frequency_slope :
    HasDerivAt (fun x : ℝ => Real.sqrt (1/3*x)) (1/2) (1/3) := by
  have h := ((hasDerivAt_id' (1/3:ℝ)).const_mul (1/3:ℝ)).sqrt
    (show (fun x : ℝ => 1/3*x) (1/3) ≠ 0 by norm_num)
  have hs : Real.sqrt (1/3*(1/3)) = 1/3 := by
    rw [← sq,Real.sqrt_sq (by norm_num)]
  simpa only [hs, mul_one, show (1/3:ℝ)/(2*(1/3)) = 1/2 by norm_num] using! h

/-- Eq. (22). The factor is 12 from the SIC Bloch metric, three
identical marginals, and 1/4 from the angular infidelity. -/
theorem aligned_sic_eq22 (n : ℕ) (hn : 0 < n) :
    12 * 3 * localMoment n ![1/3,2/3] ![2/3,-1/3] (1/2) / 4 = 1/(2*n:ℝ) := by
  rw [localMoment_eq _ _ (2/9) (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) _ hn]
  ring

/-- Per transverse axis the two equally sampled terms in the negative
log-likelihood are (s-u)²/2 and s²/4 at quadratic order. -/
theorem mub_local_optimum (u s : ℝ) :
    (s-u)^2/2+s^2/4 = u^2/6 + 3/4*(s-2/3*u)^2 ∧
    (u^2/6 = (s-u)^2/2+s^2/4 ↔ s = 2/3*u) := by
  have h : (s-u)^2/2+s^2/4 = u^2/6 + 3/4*(s-2/3*u)^2 := by ring
  refine ⟨h,?_⟩
  rw [h]
  norm_num [sub_eq_zero]

/-- Eq. (23) for N=3m observations, m in each of the three bases. -/
theorem aligned_mub_eq23 (m : ℕ) (hm : 0 < m) :
    2 * localMoment m ![1/2,1/2] ![1,-1] (2/3) / 4 = 2/(3*(3*m):ℝ) := by
  rw [localMoment_eq _ _ 1 (by norm_num [Fin.sum_univ_two])
    (by norm_num [Fin.sum_univ_two]) (by norm_num [Fin.sum_univ_two]) _ hm]
  ring

end QatlibQuantumMeasurement.Papers.AdaptPurity18
