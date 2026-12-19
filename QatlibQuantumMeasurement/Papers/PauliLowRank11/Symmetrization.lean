module

public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.Estimator
public import QatlibQuantumMeasurement.Papers.PauliLowRank11.RecoveryAndNNQ

/-!
# Restricted-error symmetrization for iid finite sampling

Equations (19)–(26). For each sign vector swap the corresponding
coordinates of two independent measurement records. The weights are
preserved even when the iid sampling law is not uniform. The argument
applies to a seminorm of restricted quadratic forms.
-/

open Real Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling

noncomputable section

variable {α E : Type*} [Fintype α] [SeminormedAddCommGroup E] [NormedSpace ℝ E]
  {m : ℕ}

@[expose] public def total (X : α → E) (z : Fin m → α) := ∑ j, X (z j)

@[expose] public def signed (X : α → E) (s : Fin m → Bool) (z : Fin m → α) :=
  ∑ j, if s j then X (z j) else -X (z j)

@[expose] public def center (p : FinDist α) (X : α → E) (m : ℕ) :=
  ∑ z : Fin m → α, p.probOf z • total X z

@[expose] public def meanError (p : FinDist α) (X : α → E) (m : ℕ) :=
  ∑ z : Fin m → α, p.probOf z * ‖total X z - center p X m‖

private lemma nn (p : FinDist α) (z : Fin m → α) : 0 ≤ p.probOf z :=
  prod_nonneg fun i _ => p.nonneg (z i)

private def swapAt (s : Fin m → Bool) (z : (Fin m → α) × (Fin m → α)) :=
  ((fun i => if s i then z.1 i else z.2 i),(fun i => if s i then z.2 i else z.1 i))

omit [NormedSpace ℝ E] in
private lemma swap_sum (p : FinDist α) (X : α → E) (s : Fin m → Bool) :
    (∑ z : Fin m → α, ∑ w : Fin m → α, p.probOf z * p.probOf w *
      ‖total X z - total X w‖) =
     ∑ z : Fin m → α, ∑ w : Fin m → α, p.probOf z * p.probOf w *
      ‖signed X s z - signed X s w‖ := by
  have hin : Function.Involutive (swapAt (α:=α) s) := by
    intro z
    ext i <;> simp [swapAt] <;> split <;> rfl
  let F := fun z : (Fin m → α) × (Fin m → α) =>
    p.probOf z.1 * p.probOf z.2 * ‖total X z.1 - total X z.2‖
  have he := Equiv.sum_comp hin.toPerm F
  rw [Fintype.sum_prod_type,Fintype.sum_prod_type] at he
  refine he.symm.trans (sum_congr rfl ?_)
  intro z _
  refine sum_congr rfl fun w _ => ?_
  have hp : p.probOf (swapAt s (z,w)).1 * p.probOf (swapAt s (z,w)).2 =
      p.probOf z * p.probOf w := by
    rw [FinDist.probOf,FinDist.probOf,FinDist.probOf,FinDist.probOf,← prod_mul_distrib,
      ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    by_cases h : s i <;> simp [swapAt,h,mul_comm]
  have hx : total X (swapAt s (z,w)).1 - total X (swapAt s (z,w)).2 =
      signed X s z - signed X s w := by
    unfold total signed
    rw [← sum_sub_distrib,← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases h : s j <;> simp [swapAt,h,sub_eq_add_neg,add_comm]
  change p.probOf (swapAt s (z,w)).1 * p.probOf (swapAt s (z,w)).2 *
    ‖total X (swapAt s (z,w)).1 - total X (swapAt s (z,w)).2‖ = _
  rw [hp,hx]

private lemma ghost (p : FinDist α) (X : α → E) (z : Fin m → α) :
    ‖total X z - center p X m‖ ≤
      ∑ w : Fin m → α, p.probOf w * ‖total X z - total X w‖ := by
  have he : total X z - center p X m =
      ∑ w : Fin m → α, p.probOf w • (total X z - total X w) := by
    simp only [smul_sub,sum_sub_distrib,← sum_smul,p.sum_probOf,one_smul,center]
  rw [he]
  exact (norm_sum_le _ _).trans (sum_le_sum fun w _ => by rw [norm_smul,
    Real.norm_of_nonneg (nn p w)])

private lemma fixed_sign (p : FinDist α) (X : α → E) (s : Fin m → Bool) :
    meanError p X m ≤ 2 * ∑ z : Fin m → α, p.probOf z * ‖signed X s z‖ := by
  calc
    _ ≤ ∑ z : Fin m → α, ∑ w : Fin m → α, p.probOf z * p.probOf w *
      ‖total X z - total X w‖ := by
      refine sum_le_sum fun z _ => ?_
      simpa only [mul_sum,mul_assoc] using mul_le_mul_of_nonneg_left (ghost p X z) (nn p z)
    _ ≤ ∑ z : Fin m → α, ∑ w : Fin m → α, p.probOf z * p.probOf w *
        (‖signed X s z‖ + ‖signed X s w‖) := by
      rw [swap_sum p X s]
      exact sum_le_sum fun z _ => sum_le_sum fun w _ => mul_le_mul_of_nonneg_left
        (norm_sub_le _ _) (mul_nonneg (nn p z) (nn p w))
    _ = _ := by
      simp only [mul_add,sum_add_distrib]
      rw [sum_comm (f:=fun z w : Fin m → α => p.probOf z * p.probOf w * ‖signed X s w‖)]
      simp only [← sum_mul,← mul_sum,p.sum_probOf,mul_one,one_mul,two_mul]

/-- Equation (19) for the uniform sign distribution. -/
public theorem symmetrize (p : FinDist α) (X : α → E) (m : ℕ) :
    meanError p X m ≤ 2 * ∑ z : Fin m → α, p.probOf z *
      ((∑ s : Fin m → Bool, ‖signed X s z‖) / (2:ℝ)^m) := by
  have h := sum_le_sum (s:=univ) (fun s _ => fixed_sign (m:=m) p X s)
  rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_bool,nsmul_eq_mul,
    ← mul_sum,sum_comm] at h
  push_cast at h
  simp_rw [← mul_sum] at h
  simp_rw [← mul_div_assoc,← sum_div,← mul_div_assoc]
  rw [le_div_iff₀ (by positivity),mul_comm]
  exact h

private lemma root_bound (p : FinDist α) (X : α → E) (m : ℕ) (hc : ‖center p X m‖ ≤ 1) :
    ∑ z : Fin m → α, p.probOf z * √(‖total X z‖) ≤ √(meanError p X m+1) := by
  have h := Real.sum_sqrt_mul_sqrt_le univ (f:=fun z : Fin m → α => p.probOf z)
    (g:=fun z => p.probOf z * ‖total X z‖) (nn p) (fun z => mul_nonneg (nn p z) (norm_nonneg _))
  rw [p.sum_probOf,sqrt_one,one_mul] at h
  have ht (z : Fin m → α) : √(p.probOf z)*√(p.probOf z*‖total X z‖) =
      p.probOf z * √(‖total X z‖) := by
    rw [sqrt_mul (nn p z),← mul_assoc,← sq,sq_sqrt (nn p z)]
  simp_rw [ht] at h
  refine h.trans (sqrt_le_sqrt ?_)
  calc
    _ ≤ ∑ z : Fin m → α, p.probOf z * (‖total X z - center p X m‖ + 1) := by
      refine sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (nn p z)
      exact (norm_le_norm_sub_add (total X z) _).trans (by linarith)
    _ = _ := by simp [meanError,mul_add,sum_add_distrib,p.sum_probOf]

/-- Equation (26) from the per-record Rademacher estimate of Lemma 3.1.
This includes the quadratic estimate. -/
public theorem mean_rip (p : FinDist α) (X : α → E) {d r : ℕ} (hd : 2≤d) (hr : 1≤r)
    {C K lam : ℝ} (hC : 0<C) (hK : 0<K) (hl : 1≤lam)
    (hm : lam * (4 * C^2 * (d:ℝ) * (r:ℝ) * K^2 * (Real.log d)^6) ≤ (m:ℝ))
    (hc : ‖center p X m‖ ≤ 1)
    (hR : ∀ z : Fin m → α, ((∑ s : Fin m → Bool, ‖signed X s z‖) / (2:ℝ)^m) ≤
      √(‖total X z‖) * (√r * C * K * (Real.log d)^3) * √((d:ℝ)/m)) :
    meanError p X m ≤ 1/lam + 1/√lam := by
  have hn : 0 ≤ meanError p X m := sum_nonneg fun z _ => mul_nonneg (nn p z) (norm_nonneg _)
  have hlog : 0 < Real.log d := Real.log_pos (by exact_mod_cast hd)
  apply (mean_rip_error_bound_eq25_eq26 hd hr hn hC hK hl hm ?_).2.2
  refine (symmetrize p X m).trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left
    (sum_le_sum (s:=univ) fun z _ => mul_le_mul_of_nonneg_left (hR z) (nn p z))
    (show (0:ℝ)≤2 by norm_num)) ?_
  simp only [← mul_assoc,← sum_mul]
  gcongr
  exact root_bound p X m hc

end
end QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling
