module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# The positive increment in Theorem 1

For k<n the log equation is equivalent to a polynomial level set.
This includes k=0 with the convention 0 log 0 = 0. For k=n there is
no positive increment in the probability simplex.
-/

namespace QatlibQuantumMeasurement.Papers.WangScholz19

noncomputable section

def divergence (x q : ℝ) :=
  x*Real.log (x/q) + (1-x)*Real.log ((1-x)/(1-q))

def Root (n k : ℕ) (ε q : ℝ) : Prop :=
  k/(n:ℝ) < q ∧ q < 1 ∧ (n:ℝ)*divergence (k/n) q = -Real.log ε

/-- At the all-success record the prescribed positive displacement
cannot give another probability. -/
theorem no_increment_at_all {n : ℕ} (hn : 0 < n) :
    ¬ ∃ δ : ℝ, 0 < δ ∧ (n:ℝ)/n + δ ≤ 1 := by
  rw [div_self (by positivity : (n:ℝ) ≠ 0)]
  rintro ⟨δ,hδ,h⟩
  linarith

variable {n k : ℕ} {ε q : ℝ}

private lemma freq (hk : k < n) : (k:ℝ)/n < 1 :=
  (div_lt_one (by exact_mod_cast (show 0 < n by omega))).mpr (by exact_mod_cast hk)

private lemma equation (hk : k < n) (he : 0 < ε)
    (hl : k/(n:ℝ) < q) (hu : q < 1) :
    (n:ℝ)*divergence (k/n) q = -Real.log ε ↔
      ε * (((k:ℝ)/n)/q)^k * ((1-(k:ℝ)/n)/(1-q))^(n-k) = 1 := by
  let x := (k:ℝ)/n
  have hn : 0 < n := by omega
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < 1 := freq hk
  have hp : 0 < q := hx.trans_lt hl
  have hu' : 0 < 1-q := by linarith
  have ha : 0 < (x/q)^k := by
    by_cases h : k = 0
    · simp [h]
    have : 0 < k := Nat.pos_of_ne_zero h
    unfold x
    positivity
  have hb : 0 < ((1-x)/(1-q))^(n-k) :=
    pow_pos (div_pos (sub_pos.mpr hx') hu') _
  have hab : 0 < ε * (x/q)^k * ((1-x)/(1-q))^(n-k) := by positivity
  have hnx : n*x = k := by unfold x; field_simp
  rw [← Real.log_injOn_pos.eq_iff (show ε * (x/q)^k * ((1-x)/(1-q))^(n-k) ∈ Set.Ioi 0 from hab)
    (show (1:ℝ) ∈ Set.Ioi 0 from one_pos),Real.log_mul (mul_pos he ha).ne' hb.ne',
    Real.log_mul he.ne' ha.ne',Real.log_pow,Real.log_pow,Real.log_one,Nat.cast_sub hk.le]
  change (n:ℝ)*divergence x q = _ ↔ _
  unfold divergence
  rw [mul_add,← mul_assoc,hnx,← mul_assoc,mul_sub,mul_one,hnx]
  constructor <;> intro h <;> linarith

/-- A root exists for every nonsaturated count and every proper risk. -/
theorem exists_root (hk : k < n) (he : 0 < ε) (hu : ε < 1) :
    ∃ q, Root n k ε q := by
  let x := (k:ℝ)/n
  let F := fun y : ℝ => y^k * (1-y)^(n-k)
  have hx : x < 1 := freq hk
  have hn : 0 < n := by omega
  have hx0 : 0 ≤ x := by unfold x; positivity
  have hf : 0 < F x := by
    refine mul_pos ?_ (pow_pos (sub_pos.mpr hx) _)
    by_cases h : k = 0
    · simp [h]
    have : 0 < k := Nat.pos_of_ne_zero h
    unfold x
    positivity
  have hc : Continuous F := by unfold F; fun_prop
  have hz : F 1 = 0 := by simp [F,zero_pow (show n-k ≠ 0 by omega)]
  have ha : F 1 < ε*F x := by rw [hz]; positivity
  have hb : ε*F x < F x := by nlinarith
  obtain ⟨q,⟨hl,hq⟩,heq⟩ := intermediate_value_Icc' hx.le hc.continuousOn ⟨ha.le,hb.le⟩
  have hxq : x < q := hl.lt_of_ne (fun h => hb.ne (heq.symm.trans (congrArg F h.symm)))
  have hq1 : q < 1 := hq.lt_of_ne (fun h => ha.ne ((congrArg F h.symm).trans heq))
  refine ⟨q,hxq,hq1,(equation hk he hxq hq1).mpr ?_⟩
  have hq0 : 0 < q := hx0.trans_lt hxq
  have hq' : 0 < 1-q := by linarith
  change ε * (x/q)^k * ((1-x)/(1-q))^(n-k) = 1
  rw [div_pow (1-x) (1-q),div_pow x q,mul_assoc ε,div_mul_div_comm,← mul_div_assoc,div_eq_iff (by positivity)]
  unfold F at heq
  rw [one_mul]
  exact heq.symm

/-- The likelihood ratio at the chosen threshold, used in Appendix A. -/
theorem Root.weight (hk : k < n) (he : 0 < ε) (h : Root n k ε q) :
    ε * (((k:ℝ)/n)/q)^k * ((1-(k:ℝ)/n)/(1-q))^(n-k) = 1 :=
  (equation hk he h.1 h.2.1).mp h.2.2

end
end QatlibQuantumMeasurement.Papers.WangScholz19
