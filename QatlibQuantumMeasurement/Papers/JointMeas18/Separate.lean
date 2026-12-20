module

public import QatlibQuantumMeasurement.Papers.JointMeas18.JointEstimation
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# The two log-likelihood updates and the stopping expression

Each index records a preparation, setting and reported outcome.
For the detector block, B is the table of conditional probabilities
of latent outcomes and r is the column of Q used by a record.
-/

open Matrix Finset
namespace QatlibQuantumMeasurement.Papers.JointMeas18
noncomputable section
variable {ι κ β n : Type*} [Fintype ι] [Fintype κ] [Fintype n]
local notation "M" => Matrix n n ℂ

/-- The count-weighted objective of Eq. (10). -/
@[expose] public def score (w : ι → ℕ) (p : ι → ℝ) :=
  ∑ i, (w i:ℝ)*Real.log (p i)

private lemma concavity (w : ι → ℕ) (p q : ι → ℝ) (hp : ∀ i, 0<p i) (hq : ∀ i, 0<q i)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    a*score w p + b*score w q ≤ score w (fun i => a*p i + b*q i) := by
  simp only [score,mul_sum,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (hp i) (hq i) ha hb hs
  simp only [smul_eq_mul] at h
  simpa only [mul_add,mul_left_comm (w i:ℝ) a,mul_left_comm (w i:ℝ) b] using
    mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (w i))

/-- State update at fixed engineered effects. The state family may
include fixed reference experiments, for which the two inputs agree. -/
public theorem state_concave (w : ι → ℕ) (F X Y : ι → M)
    (hx : ∀ i, 0<(bornProb (F i) (X i)).re) (hy : ∀ i, 0<(bornProb (F i) (Y i)).re)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    a*score w (fun i => (bornProb (F i) (X i)).re) +
    b*score w (fun i => (bornProb (F i) (Y i)).re) ≤
      score w (fun i => (bornProb (F i) (a • X i + b • Y i)).re) := by
  simpa only [bornProb,mul_add,Matrix.mul_smul,trace_add,trace_smul,Complex.add_re,
    Complex.smul_re,smul_eq_mul] using concavity w _ _ hx hy ha hb hs

/-- Linear response of the latent population table to the stochastic detector. -/
@[expose] public def response (B : ι → κ → ℝ) (r : ι → β) (Q : κ → β → ℝ) (i : ι) :=
  ∑ k, B i k * Q k (r i)

/-- Equation (16) at fixed states. -/
public theorem detector_concave (w : ι → ℕ) (B : ι → κ → ℝ) (r : ι → β)
    (Q R : κ → β → ℝ) (hq : ∀ i, 0<response B r Q i) (hr : ∀ i, 0<response B r R i)
    {a b : ℝ} (ha : 0≤a) (hb : 0≤b) (hs : a+b=1) :
    a*score w (response B r Q) + b*score w (response B r R) ≤
      score w (response B r (a • Q+b • R)) := by
  have h : response B r (a • Q+b • R) = fun i => a*response B r Q i + b*response B r R i := by
    funext i
    simp only [response,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_add,mul_sum,sum_add_distrib]
    simp [mul_left_comm]
  rw [h]
  exact concavity w _ _ hq hr ha hb hs

/-- Corrected tangent bound. The direction is candidate minus current. -/
public theorem corrected_gap (w : ι → ℕ) (B : ι → κ → ℝ) (r : ι → β)
    (Q R : κ → β → ℝ) (hq : ∀ i, 0<response B r Q i) (hr : ∀ i, 0<response B r R i) :
    score w (response B r R) - score w (response B r Q) ≤
    ∑ k, ∑ i, (R k (r i)-Q k (r i)) * (w i:ℝ) * B i k / response B r Q i := by
  rw [score,score,← sum_sub_distrib,sum_comm (f:=fun k i =>
    (R k (r i)-Q k (r i)) * (w i:ℝ) * B i k / response B r Q i)]
  refine sum_le_sum fun i _ => ?_
  let p := response B r Q i
  let q := response B r R i
  have h : Real.log q - Real.log p ≤ (q-p)/p := by
    rw [sub_div,div_self (hq i).ne',← Real.log_div (hr i).ne' (hq i).ne']
    exact Real.log_le_sub_one_of_pos (div_pos (hr i) (hq i))
  rw [← mul_sub]
  refine (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α:=ℝ) (w i))).trans_eq ?_
  simp only [p,q,response,← sum_sub_distrib,sum_div,mul_sum]
  exact sum_congr rfl fun k _ => by ring

/-- Appendix C. Two counts (one per bin) and a single stochastic row
invalidate both (C2) and its maximization in (C3). -/
public theorem stopping_counterexample :
    let L := fun x y : ℝ => Real.log x + Real.log y
    HasDerivAt (fun x => L x (31/32)) 32 (1/32) ∧
    HasDerivAt (fun y => L (1/32) y) (32/31) (31/32) ∧
    (∀ x y, 0<x → 0<y → x+y=1 → L x y ≤ L (1/2) (1/2)) ∧
    (∀ x y, 0≤x → 0≤y → x+y=1 →
      (1/32-x)*32+(31/32-y)*(32/31) < L (1/2) (1/2) - L (1/32) (31/32)) := by
  intro L
  refine ⟨?_,?_,?_,?_⟩
  · simpa [L] using (Real.hasDerivAt_log (by norm_num : (1:ℝ)/32 ≠ 0)).add_const (Real.log (31/32))
  · convert (Real.hasDerivAt_log (by norm_num : (31:ℝ)/32 ≠ 0)).const_add
      (Real.log (1/32)) using 1
    norm_num
  · intro x y hx hy h
    unfold L
    rw [← Real.log_mul hx.ne' hy.ne',← Real.log_mul (by norm_num) (by norm_num)]
    apply Real.log_le_log (by positivity)
    nlinarith [sq_nonneg (x-y),congrArg (fun t : ℝ => t^2) h]
  · intro x y hx hy h
    have ht := Real.log_lt_sub_one_of_pos (by norm_num : 0 < (1/2:ℝ)) (by norm_num)
    have hu := Real.log_lt_log (by norm_num : 0 < (1/2:ℝ)^(-2:ℤ))
      (by norm_num : (1/2:ℝ)^(-2:ℤ) < (1/2*(1/2))/(1/32*(31/32)))
    rw [Real.log_zpow,Real.log_div (by norm_num : (1/2*(1/2):ℝ) ≠ 0) (by norm_num),
      Real.log_mul (by norm_num) (by norm_num),Real.log_mul (by norm_num) (by norm_num)] at hu
    push_cast at hu
    unfold L
    linarith
end
end QatlibQuantumMeasurement.Papers.JointMeas18
