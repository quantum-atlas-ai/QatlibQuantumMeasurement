module

public import Mathlib.Probability.IdentDistrib
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# The spherical tail in (55)

For a rotationally invariant unit vector the coordinate multiplied
by √n has the same law as any signed sum of the coordinates. Average
the latter over all sign choices and use the exponential bound on cosh.
This avoids requiring independence of the spherical coordinates.
-/

open Real MeasureTheory ProbabilityTheory

namespace QatlibQuantumMeasurement.Papers.CVCompSens11.Sphere

noncomputable section

variable {n : ℕ}

private def signs (b : Bool) : ℝ := if b then 1 else -1

private def scalar (v : Fin n → ℝ) (s : Fin n → Bool) :=
  ∑ i, signs (s i) * v i

private lemma mgf (v : Fin n → ℝ) (hv : ∑ i, v i ^ 2 ≤ 1) (t : ℝ) :
    ∑ s, exp (t * scalar v s) ≤ (2:ℝ)^n * exp (t^2/2) := by
  let f (i : Fin n) (b) := exp (t * (signs b * v i))
  have h (i) : ∑ b, f i b ≤ 2 * exp ((t*v i)^2 / 2) := by
    have he := cosh_le_exp_half_sq (t*v i)
    rw [cosh_eq] at he
    simp [f,signs]
    linarith
  calc
    _ = ∏ i, ∑ b, f i b := by simp_rw [scalar,Finset.mul_sum,Real.exp_sum,Fintype.prod_sum];rfl
    _ ≤ ∏ i, (2 * exp ((t*v i)^2 / 2)) := Finset.prod_le_prod₀
      (fun _ _ => Finset.sum_nonneg fun _ _ => (exp_pos _).le) (fun i _ => h i)
    _ ≤ _ := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply exp_le_exp.mpr
      simp_rw [mul_pow,← Finset.sum_div,← Finset.mul_sum]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hv) (by norm_num)

private def projection (v : Fin n → ℂ) (s : Fin n → Bool) :=
  ∑ i, (signs (s i):ℂ) * v i

private lemma two_sides (v : Fin n → ℝ) (hv : ∑ i, v i^2 ≤ 1) (t : ℝ) :
    ∑ s, (exp (t*scalar v s)+exp (-t*scalar v s)) ≤ 2*(2:ℝ)^n*exp (t^2/2) := by
  rw [Finset.sum_add_distrib]
  have h := mgf v hv (-t)
  rw [neg_sq] at h
  linarith [mgf v hv t]

private lemma one_large (a t : ℝ) (h : t^2 ≤ a^2) :
    exp (t^2) ≤ exp (t*a) + exp (-t*a) := by
  rcases le_total 0 (t*a) with ha|ha
  · refine le_add_of_le_of_nonneg (exp_le_exp.mpr ?_) (exp_pos _).le
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]
  · refine le_add_of_nonneg_of_le (exp_pos _).le (exp_le_exp.mpr ?_)
    nlinarith [mul_le_mul_of_nonneg_left h (sq_nonneg t)]

private lemma count (v : Fin n → ℂ) (hv : ∑ i, ‖v i‖^2 = 1) (ν : ℝ) (hν : 0 ≤ ν) :
    (∑ s, if ν < ‖projection v s‖^2 then (1:ℝ) else 0) ≤
      (2:ℝ)^n * (4 * exp (-ν/4)) := by
  let a := fun i => (v i).re
  let b := fun i => (v i).im
  have he : (∑ i, a i^2) + (∑ i, b i^2) = 1 := by
    simp_rw [Complex.sq_norm,Complex.normSq_apply,Finset.sum_add_distrib] at hv
    simpa only [a,b,sq] using hv
  have ha : ∑ i, a i^2 ≤ 1 := by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (b i))]
  have hb : ∑ i, b i^2 ≤ 1 := by linarith [Finset.sum_nonneg (s:=Finset.univ) (fun i _ => sq_nonneg (a i))]
  let t := √(ν/2)
  have ht : t^2 = ν/2 := sq_sqrt (by positivity)
  apply le_of_mul_le_mul_left _ (exp_pos (t^2))
  rw [Finset.mul_sum]
  calc
    _ ≤ ∑ s, ((exp (t*scalar a s)+exp (-t*scalar a s)) +
        (exp (t*scalar b s)+exp (-t*scalar b s))) := by
      refine Finset.sum_le_sum fun s _ => ?_
      split
      next h =>
        have hx : ‖projection v s‖^2 = scalar a s ^ 2 + scalar b s ^ 2 := by
          rw [Complex.sq_norm,Complex.normSq_apply]
          simp [projection,scalar,a,b,Complex.re_sum,Complex.im_sum,sq]
        rw [mul_one]
        rcases le_total (t^2) (scalar a s^2) with h1|h1
        · exact le_add_of_le_of_nonneg (one_large _ _ h1) (by positivity)
        · exact le_add_of_nonneg_of_le (by positivity) (one_large _ _ (by linarith))
      next => simp;positivity
    _ ≤ 2*2^n*exp (t^2/2) + 2*2^n*exp (t^2/2) := by
      rw [Finset.sum_add_distrib]
      exact add_le_add (two_sides a ha t) (two_sides b hb t)
    _ = _ := by
      rw [ht,show ν/2/2 = ν/2+(-ν/4) by ring,exp_add]
      ring

/-- Equation (55). The distributional assumption is rotational symmetry
for projections with the same squared length n. -/
public theorem coordinate_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (X : Ω → Fin n → ℂ)
    (hm : ∀ i, Measurable (fun ω => X ω i)) (hn : ∀ᵐ ω ∂μ, ∑ i, ‖X ω i‖^2 = 1)
    (i : Fin n)
    (hrot : ∀ u : Fin n → ℂ, ∑ j, ‖u j‖^2 = (n:ℝ) →
      IdentDistrib (fun ω => (√(n:ℝ):ℂ) * X ω i) (fun ω => ∑ j, u j * X ω j) μ μ)
    (ν : ℝ) (hν : 0 ≤ ν) :
    μ.real {ω | ν/(n:ℝ) < ‖X ω i‖^2} ≤ 2*exp (-ν/8) := by
  have hpos : 0 < (n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
  let A := {ω | ν/(n:ℝ) < ‖X ω i‖^2}
  let B (s) := {ω | ν < ‖projection (X ω) s‖^2}
  have hmB (s) : MeasurableSet (B s) := by
    apply measurableSet_lt measurable_const
    unfold projection
    exact (Finset.measurable_fun_sum _ fun j _ => measurable_const.mul (hm j)).norm.pow_const _
  have hB (s : Fin n → Bool) : μ.real (B s) = μ.real A := by
    have hs : ∑ j, ‖(signs (s j):ℂ)‖^2 = (n:ℝ) := by
      have h (j) : ‖(signs (s j):ℂ)‖^2 = 1 := by cases hh : s j <;> norm_num [signs]
      simp only [h];simp
    have he := (hrot _ hs).measure_mem_eq (s:={z : ℂ | ν < ‖z‖^2})
      (measurableSet_lt measurable_const (measurable_id.norm.pow_const 2))
    have hA : (fun ω => (√(n:ℝ):ℂ) * X ω i) ⁻¹' {z : ℂ | ν < ‖z‖^2} = A := by
      ext ω
      simp only [Set.mem_preimage,Set.mem_ofPred_eq,norm_mul,mul_pow,Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _),sq_sqrt hpos.le,A,div_lt_iff₀ hpos,mul_comm]
    rw [hA] at he
    exact congrArg ENNReal.toReal he.symm
  have hsum : (2:ℝ)^n * μ.real A ≤ 2^n * (4 * exp (-ν/4)) := by
    let F := fun (s : Fin n → Bool) => (B s).indicator (fun _ => (1:ℝ))
    have hi (s) : Integrable (F s) μ := (integrable_const 1).indicator (hmB s)
    have hh : (∫ ω, ∑ s, F s ω ∂μ) ≤ ∫ _ : Ω, (2:ℝ)^n * (4 * exp (-ν/4)) ∂μ := by
      apply integral_mono_ae (integrable_finsetSum _ (fun i _ => hi i)) (integrable_const _)
      filter_upwards [hn] with ω hw
      simpa [F,B,Set.indicator] using count _ hw ν hν
    rw [integral_finsetSum _ (fun i _ => hi i)] at hh
    have he (s) : (∫ ω, F s ω ∂μ) = μ.real A := by
      unfold F
      rw [← hB s,integral_indicator (hmB s),setIntegral_const,
        smul_eq_mul,mul_one]
    simpa [he,Fintype.card_fun] using hh
  have ha : μ.real A ≤ 1 := by simp
  have hb := le_of_mul_le_mul_left hsum (by positivity)
  rw [show -ν/4 = -ν/8 + -ν/8 by ring,exp_add] at hb
  change μ.real A ≤ _
  rcases le_total 1 (2*exp (-ν/8)) with h|h
  · exact ha.trans h
  · nlinarith [exp_pos (-ν/8)]

end
end QatlibQuantumMeasurement.Papers.CVCompSens11.Sphere
