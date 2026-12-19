module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Integration inverse for the Cahill–Glauber distributions

Section 4.3 and Lemma 2 of arXiv:0909.3416v1. The external input is the
ordinary associated Laguerre orthogonality relation cited on p. 14.
Substitution, the radial factors and the exchange with the infinite sum
are proved here. In particular the coefficients need only be bounded,
as is the case for the entries of a density matrix.
-/

open MeasureTheory Set
open Finset (range)
open scoped Nat

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SDistRecon09

/-- Associated Laguerre polynomial as in the display following (14). -/
noncomputable def laguerre (k n : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ range (n+1), (-1 : ℝ)^j / j.factorial * (n+k).choose (n-j) * x^j

/-- The standard orthogonality relation quoted from Ref. [15], with
Γ(n+k+1) evaluated at its positive integer argument. -/
def LaguerreOrthogonal (k : ℕ) : Prop :=
  ∀ n m : ℕ, (∫ x in Ioi (0 : ℝ), Real.exp (-x) * x^k * laguerre k n x * laguerre k m x) =
    if n = m then ((n+k).factorial : ℝ) / (n.factorial : ℝ) else 0

noncomputable def radialCoeff (k n : ℕ) : ℝ := Real.sqrt (n.factorial / ((n+k).factorial : ℝ))

/-- The kernel Kᶻ_{n,n+k}(r) from (14) for nonzero real z. -/
noncomputable def radialKernel (z : ℝ) (k n : ℕ) (r : ℝ) : ℝ :=
  radialCoeff k n * (1-z)^(k+1) * Real.exp (-(1-z)*r^2) * r^k *
    z^n * laguerre k n ((2-z-z⁻¹)*r^2)

/-- The k-th angular mode from the rightmost series of (16).
Here a n denotes the density matrix entry ρ_{n+k,n}. -/
noncomputable def radialMode (z : ℝ) (k : ℕ) (a : ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑' n, a n * radialKernel z k n r

private noncomputable def axis (k n : ℕ) (x : ℝ) := radialCoeff k n * laguerre k n x

private noncomputable def radial (c : ℝ) (k n m : ℕ) (r : ℝ) :=
  let x := c*r^2
  2*c*r * (Real.exp (-x) * x^k) * (axis k n x * axis k m x)

private lemma substitution {c : ℝ} (hc : 0 < c) (f : ℝ → ℝ) :
    (∫ x in Ioi (0 : ℝ), f x) = ∫ r in Ioi (0 : ℝ), 2*c*r * f (c*r^2) := by
  let g := fun r : ℝ => c*r^2
  have he : g '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨r,hr,rfl⟩
      change 0 < r at hr
      exact show 0 < c*r^2 by positivity
    · intro hx
      change 0 < x at hx
      refine ⟨Real.sqrt (x/c), Real.sqrt_pos.mpr (div_pos hx hc), ?_⟩
      unfold g
      rw [Real.sq_sqrt (div_pos hx hc).le, mul_div_cancel₀ _ hc.ne']
  have hi : Set.InjOn g (Ioi 0) := by
    intro r hr t ht h
    have hsq := mul_left_cancel₀ hc.ne' (show c*r^2 = c*t^2 from h)
    nlinarith [show 0 < r from hr, show 0 < t from ht]
  have hd (r : ℝ) (_ : r ∈ Ioi 0) : HasDerivWithinAt g (2*c*r) (Ioi 0) r := by
    have h := ((hasDerivAt_id' r).pow 2).const_mul c
    convert h.hasDerivWithinAt using 1
    norm_num
    ring
  conv_lhs => rw [← he, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hd hi]
  refine setIntegral_congr_fun measurableSet_Ioi fun r hr => ?_
  change 0 < r at hr
  rw [abs_of_pos (by positivity : 0 < 2*c*r), smul_eq_mul]

private lemma radial_eval {k : ℕ} (hl : LaguerreOrthogonal k) {c : ℝ} (hc : 0 < c)
    (n m : ℕ) : (∫ r in Ioi (0 : ℝ), radial c k n m r) = if n=m then 1 else 0 := by
  let F := fun x : ℝ => Real.exp (-x) * x^k * laguerre k n x * laguerre k m x
  have he : radial c k n m = fun r => (radialCoeff k n * radialCoeff k m) * (2*c*r * F (c*r^2)) := by
    ext r
    simp only [radial, F, axis]
    ring
  rw [he, integral_const_mul, ← substitution hc F]
  unfold F
  rw [hl n m]
  by_cases hn : n = m
  · subst m
    have hp : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos
    have hq : 0 < ((n+k).factorial : ℝ) := by exact_mod_cast (n+k).factorial_pos
    simp only [↓reduceIte, radialCoeff, Real.mul_self_sqrt (div_pos hp hq).le]
    field_simp
  · simp [hn]

private lemma radial_norm {k : ℕ} (hl : LaguerreOrthogonal k) {c : ℝ} (hc : 0 < c)
    (n m : ℕ) :
    IntegrableOn (radial c k n m) (Ioi 0) ∧
    (∫ r in Ioi (0 : ℝ), ‖radial c k n m r‖) ≤ 1 := by
  have h0 (j : ℕ) : (∫ r in Ioi (0 : ℝ), radial c k j j r) = 1 := by
    simpa using radial_eval hl hc j j
  have hi (j : ℕ) := integrable_of_integral_eq_one (h0 j)
  let μ := volume.restrict (Ioi (0 : ℝ))
  let b := fun r => (radial c k n n r + radial c k m m r) / 2
  have hb : Integrable b μ := ((hi n).add (hi m)).div_const _
  have h : ∀ᵐ r ∂μ, ‖radial c k n m r‖ ≤ b r := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    change 0 < r at hr
    let x := c*r^2
    let A := 2*c*r * (Real.exp (-x) * x^k)
    have hA : 0 ≤ A := by unfold A x; positivity
    let u := axis k n x
    let v := axis k m x
    change ‖A * (u * v)‖ ≤ (A * (u*u) + A * (v*v)) / 2
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hA, abs_mul]
    have hsq := mul_nonneg hA (sq_nonneg (|u| - |v|))
    rw [sub_sq, sq_abs, sq_abs] at hsq
    linarith
  have hc' : Continuous (radial c k n m) := by
    unfold radial axis laguerre
    fun_prop
  have ht := hb.mono' hc'.aestronglyMeasurable h
  refine ⟨ht, (integral_mono_ae ht.norm hb h).trans_eq ?_⟩
  unfold b μ
  rw [integral_div, integral_add (hi n) (hi m), h0, h0]
  norm_num

private lemma kernel_pair (k n m : ℕ) (z : ℝ) (hz : z ≠ 0) (r : ℝ) :
    2 * (radialKernel z k n r * radialKernel z⁻¹ k m r * r) =
      (z^n * z⁻¹^m) * radial (2-z-z⁻¹) k n m r := by
  have hc : (2-z-z⁻¹) = (1-z)*(1-z⁻¹) := by field_simp; ring
  have he : Real.exp (-((2-z-z⁻¹)*r^2)) =
      Real.exp (-(1-z)*r^2) * Real.exp (-(1-z⁻¹)*r^2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hi : 2 - z⁻¹ - z⁻¹⁻¹ = 2-z-z⁻¹ := by rw [inv_inv]; ring
  simp only [radialKernel, hi, radial, axis]
  rw [he, hc]
  simp only [mul_pow, pow_succ]
  ring

/-- The integral inverse (21) for the mode expansion in (16). The theorem
uses the Laguerre identity cited on p. 14 and an arbitrary bounded sequence
of density entries. In particular there is no extra decay assumption. -/
theorem radial_inverse_eq21 (k m : ℕ) (hl : LaguerreOrthogonal k)
    (z : ℝ) (hz : z ∈ Ioo (-1 : ℝ) 0) (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ 1) :
    2 * (∫ r in Ioi (0 : ℝ), radialMode z k a r * radialKernel z⁻¹ k m r * r) = a m := by
  let c := 2-z-z⁻¹
  have hn : z < 0 := hz.2
  have hc : 0 < c := by unfold c; linarith [inv_lt_zero.mpr hn]
  let t := fun n : ℕ => a n * (↑(z^n * z⁻¹^m) : ℂ)
  let F := fun (n : ℕ) (r : ℝ) => t n * (radial c k n m r : ℂ)
  let μ := volume.restrict (Ioi (0 : ℝ))
  have hi (n : ℕ) : Integrable (F n) μ :=
    (radial_norm hl hc n m).1.ofReal.const_mul _
  have hsum : Summable (fun n => ∫ r, ‖F n r‖ ∂μ) := by
    have hgeom := (summable_geometric_of_lt_one (abs_nonneg z) (by
      rw [abs_of_neg hn]
      linarith [hz.1])).mul_right (|z⁻¹|^m)
    refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_ hgeom
    intro n
    simp only [F, norm_mul, Complex.norm_real, integral_const_mul]
    calc
      _ ≤ ‖t n‖ := mul_le_of_le_one_right (norm_nonneg _) (radial_norm hl hc n m).2
      _ ≤ _ := by
        simp only [t, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
        exact mul_le_of_le_one_left (by positivity) (ha n)
  have hpoint (r : ℝ) : 2 * (radialMode z k a r * radialKernel z⁻¹ k m r * r) = ∑' n, F n r := by
    unfold radialMode
    rw [← tsum_mul_right, ← tsum_mul_right, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    have hh := congrArg Complex.ofReal (kernel_pair k n m z hn.ne r)
    push_cast only [Complex.ofReal_mul, Complex.ofReal_ofNat] at hh
    unfold F t c
    rw [Complex.ofReal_mul, ← mul_assoc]
    push_cast only [Complex.ofReal_pow] at hh ⊢
    linear_combination a n * hh
  rw [← integral_const_mul]
  simp_rw [hpoint]
  rw [← integral_tsum_of_summable_integral_norm hi hsum]
  have hint (n : ℕ) : (∫ r, F n r ∂μ) = t n * (↑(if n=m then (1 : ℝ) else 0) : ℂ) := by
    unfold F μ
    rw [integral_const_mul, integral_complex_ofReal, radial_eval hl hc]
  simp_rw [hint]
  rw [tsum_eq_single m (fun i hi' => by simp [hi'])]
  have he : z^m * z⁻¹^m = 1 := by rw [← mul_pow, mul_inv_cancel₀ hn.ne, one_pow]
  simp only [t, he, ↓reduceIte, Complex.ofReal_one, mul_one]

end QatlibQuantumMeasurement.Papers.SDistRecon09
