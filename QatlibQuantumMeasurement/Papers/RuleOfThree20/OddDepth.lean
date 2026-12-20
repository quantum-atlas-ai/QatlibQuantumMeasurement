module

public import QatlibQuantumMeasurement.Papers.RuleOfThree20.RuleOfThreeRisk
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.LinearCombination

/-!
# Theorem 1 at arbitrary odd depth

Pair each majority count with its complement. Appending a single symbol
may produce a tie, but cannot reverse the majority. A triangular
binomial expansion gives the single-variable polynomial (22).
-/

open Finset
namespace QatlibQuantumMeasurement.Papers.RuleOfThree20
open NussCher09

noncomputable section

private def eval (p : ℝ) (n : ℕ) (F : ℝ → ℝ → ℝ) :=
  ∑ x : CopyIndex.{0,0} (Fin 2) n, F (copyWeight (binaryMass p) n x)
    (copyWeight (binaryMass (1-p)) n x)

private lemma step (p : ℝ) (n : ℕ) (F : ℝ → ℝ → ℝ) :
    eval p (n+1) F = eval p n (fun a b => F (p*a) ((1-p)*b) + F ((1-p)*a) (p*b)) := by
  change (∑ x : Fin 2 × CopyIndex.{0,0} (Fin 2) n, F
    (binaryMass p x.1 * copyWeight (binaryMass p) n x.2)
    (binaryMass (1-p) x.1 * copyWeight (binaryMass (1-p)) n x.2)) = _
  rw [Fintype.sum_prod_type,Fin.sum_univ_two]
  simp [binaryMass,eval,sum_add_distrib]

private def term (p : ℝ) (F : ℝ → ℝ → ℝ) (i j : ℕ) :=
  F ((1-p)^i * p^j) (p^i * (1-p)^j)

private lemma expand (p : ℝ) (n : ℕ) (F : ℝ → ℝ → ℝ) :
    eval p n F = ∑ i ∈ range (n+1), n.choose i • term p F i (n-i) := by
  induction n generalizing F with
  | zero =>
    change (∑ _ : PUnit, F 1 1) = _
    simp [term]
  | succ n ih =>
    rw [step,ih,sum_choose_succ_nsmul]
    simp only [term,smul_add,sum_add_distrib]
    congr 1
    · refine sum_congr rfl fun i hi => ?_
      have hi := mem_range.mp hi
      rw [show n+1-i=n-i+1 by omega,pow_succ,pow_succ]
      congr 2 <;> ring
    · refine sum_congr rfl fun i _ => ?_
      rw [pow_succ,pow_succ]
      congr 2 <;> ring

private lemma pair_middle (p : ℝ) (m : ℕ) (F : ℝ → ℝ → ℝ)
    (hf : ∀ a b, F a b = F b a) :
    eval p (2*m+1) F =
    2 * ∑ i ∈ range (m+1), (2*m+1).choose i • term p F i (2*m+1-i) := by
  let n := 2*m+1
  let f (i : ℕ) := n.choose i • term p F i (n-i)
  rw [expand]
  change ∑ i ∈ range (n+1), f i = 2 * ∑ i ∈ range (m+1), f i
  rw [show n+1=m+1+(m+1) by unfold n;omega,sum_range_add,two_mul]
  congr 1
  rw [← sum_range_reflect f]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  unfold f
  rw [show m+1-1-i=n-(m+1+i) by unfold n;omega,Nat.choose_symm (by unfold n;omega),
    Nat.sub_sub_self (by unfold n;omega)]
  simp only [term]
  rw [hf];simp only [mul_comm]

private lemma majority (p : ℝ) (hp : 1/2 ≤ p) (hu : p ≤ 1) (i j : ℕ) (h : i ≤ j) :
    p^i * (1-p)^j ≤ (1-p)^i * p^j := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  have hp0 : 0 ≤ p := by linarith
  have hq : 0 ≤ 1-p := sub_nonneg.mpr hu
  rw [pow_add,pow_add,← mul_assoc,← mul_assoc,mul_comm (p^i)]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq (by linarith) k) (by positivity)

/-- The odd-to-even equality of Theorem 1 for the actual record laws. -/
public theorem odd_even (p : ℝ) (hp : 1/2 ≤ p) (hu : p ≤ 1) (m : ℕ) :
    binarySuccess p (2*m+1) = binarySuccess p (2*m+2) := by
  suffices eval p (2*m+1) min = eval p (2*m+1+1) min by
    unfold binarySuccess
    rw [show productOverlap (binaryMass p) (binaryMass (1-p)) (2*m+1) = _ from this]
    rfl
  rw [step p (2*m+1),pair_middle _ _ _ min_comm,pair_middle _ _ _ (by
    intro a b;rw [min_comm,min_comm ((1-p)*a),add_comm])]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  let j := 2*m+1-i
  let a := (1-p)^i * p^j
  let b := p^i * (1-p)^j
  have hl : b ≤ a := majority p hp hu i j (by unfold j;omega)
  have h1 : (1-p)*b ≤ p*a := by
    have h := majority p hp hu i (j+1) (by unfold j;omega)
    unfold a b
    rw [pow_succ,pow_succ] at h
    linarith
  have h2 : p*b ≤ (1-p)*a := by
    have h := majority p hp hu (i+1) j (by unfold j;omega)
    unfold a b
    rw [pow_succ,pow_succ] at h
    linarith
  change _ • min a b = _ • (min (p*a) ((1-p)*b) + min ((1-p)*a) (p*b))
  rw [min_eq_right hl,min_eq_right h1,min_eq_right h2,← add_mul,sub_add_cancel,one_mul]

private lemma tail (p : ℝ) (hp : 1/2 ≤ p) (hu : p ≤ 1) (m : ℕ) :
    binarySuccess p (2*m+1) =
    ∑ j ∈ range (m+1), ((2*m+1).choose j:ℝ) * p^(2*m+1-j) * (1-p)^j := by
  let n := 2*m+1
  have hm := fun q => sum_copyWeight.{0,0} (binaryMass q) n
  have hmass (q : ℝ) : ∑ j, binaryMass q j = 1 := by simp [Fin.sum_univ_two,binaryMass]
  simp only [hmass,one_pow] at hm
  have ht : eval p n min + eval p n max = 2 := by
    unfold eval
    rw [← sum_add_distrib]
    simp only [min_add_max,sum_add_distrib,hm]
    norm_num
  have hs : binarySuccess p n = eval p n max / 2 := by
    change 1-eval p n min/2 = _
    linarith
  rw [hs,pair_middle _ _ _ max_comm,mul_div_cancel_left₀ _ (by norm_num)]
  refine sum_congr rfl fun i hi => ?_
  have hi := mem_range.mp hi
  unfold term
  rw [max_eq_left (majority p hp hu _ _ (by omega)),nsmul_eq_mul]
  ring

private lemma poly (p : ℝ) (m : ℕ) :
    (∑ j ∈ range (m+1), ((2*m+1).choose j:ℝ) * p^(2*m+1-j) * (1-p)^j) =
    ∑ u ∈ range (m+1), ((2*m+1).choose u:ℝ) * p^(2*m+1-u) *
      ((-1:ℝ)^(m-u) * ((2*m-u).choose (m-u):ℝ)) := by
  let n := 2*m+1
  let f (u j : ℕ) := (n.choose u:ℝ) * p^(n-u) *
    ((-1:ℝ)^(j-u) * ((n-u).choose (j-u):ℝ))
  trans ∑ j ∈ Ico 0 (m+1), ∑ u ∈ Ico 0 (j+1), f u j
  · simp only [Nat.Ico_zero_eq_range]
    refine sum_congr rfl fun j hj => ?_
    rw [sub_eq_add_neg,add_pow,mul_sum]
    refine sum_congr rfl fun u hu => ?_
    have hu := mem_range.mp hu
    have hj := mem_range.mp hj
    have hc : (n.choose j:ℝ) * (j.choose u:ℝ) = (n.choose u:ℝ) * ((n-u).choose (j-u):ℝ) := by
      exact_mod_cast Nat.choose_mul (n:=n) (show u ≤ j by omega)
    have ht : p^(n-j)*p^(j-u)=p^(n-u) := by rw [← pow_add];congr 1;unfold n;omega
    change (n.choose j:ℝ) * p^(n-j) * (1^u * (-p)^(j-u) * (j.choose u:ℝ)) = f u j
    unfold f
    rw [neg_pow,one_pow,one_mul,← ht]
    linear_combination (p^(n-j) * p^(j-u) * (-1:ℝ)^(j-u)) * hc
  rw [← sum_Ico_Ico_comm 0 (m+1) f,Nat.Ico_zero_eq_range]
  refine sum_congr rfl fun u hu => ?_
  have hu := mem_range.mp hu
  rw [sum_Ico_eq_sum_range,show m+1-u=m-u+1 by omega]
  have ha : (∑ k ∈ range (m-u+1), (-1:ℝ)^k * (((2*m-u)+1).choose k:ℝ)) =
      (-1:ℝ)^(m-u) * ((2*m-u).choose (m-u):ℝ) := by
    exact_mod_cast Int.alternating_sum_range_choose_eq_choose (n:=2*m-u) (m:=m-u)
  simp only [f,Nat.add_sub_cancel_left,← mul_sum]
  rw [show n-u=2*m-u+1 by unfold n;omega,ha]

/-- Equation (22), indexed by the complementary count u=n−i.
Here i−(n+1)/2=m−u and C(i−1,m−u)=C(i−1,m). -/
public theorem theorem_one (p : ℝ) (hp : 1/2 ≤ p) (hu : p ≤ 1) (m : ℕ) :
    binarySuccess p (2*m+1) = binarySuccess p (2*m+2) ∧
    binarySuccess p (2*m+1) =
    ∑ u ∈ range (m+1), ((2*m+1).choose u:ℝ) * p^(2*m+1-u) *
      ((-1:ℝ)^(m-u) * ((2*m-u).choose (m-u):ℝ)) :=
  ⟨odd_even p hp hu m,(tail p hp hu m).trans (poly p m)⟩

open scoped Matrix ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

/-- The odd polynomial and unchanged even success hold for all
post-processings of the repeated Lüders branches at their optimum. -/
public theorem luders_theorem_one {d : ℕ} (I : Instrument (Fin 2) d d) (E X Y : Operator d)
    (hE : E.PosSemidef) (hEc : (1 - E).PosSemidef) (hX : IsDensityOperator X)
    (hY : IsDensityOperator Y) (p : ℝ) (hp : 1/2 ≤ p) (hp1 : p ≤ 1)
    (hsX : E * X = (p : ℂ) • X) (hsY : E * Y = ((1 - p : ℝ) : ℂ) • Y)
    (h0 : ∀ A, I.branch 0 A = CFC.sqrt E * A * CFC.sqrt E)
    (h1 : ∀ A, I.branch 1 A = CFC.sqrt (1 - E) * A * CFC.sqrt (1 - E)) (m : ℕ) :
    let z := ∑ u ∈ range (m+1), ((2*m+1).choose u:ℝ) * p^(2*m+1-u) *
      ((-1:ℝ)^(m-u) * ((2*m-u).choose (m-u):ℝ))
    IsGreatest (recordSuccessSet I X Y (2*m+1)) z ∧
    IsGreatest (recordSuccessSet I X Y (2*m+2)) z := by
  have best (n : ℕ) : IsGreatest (recordSuccessSet I X Y n) (binarySuccess p n) := by
    have h := luders_min_record_error I E X Y hE hEc hX hY p (by linarith) hp1 hsX hsY h0 h1 n
    constructor
    · rcases h.1 with ⟨t,ht,he⟩
      exact ⟨t,ht,by rw [he];rfl⟩
    · rintro _ ⟨t,ht,rfl⟩
      exact sub_le_sub_left (h.2 ⟨t,ht,rfl⟩) _
  have h := theorem_one p hp hp1 m
  exact ⟨h.2 ▸ best (2*m+1),(h.1.symm.trans h.2) ▸ best (2*m+2)⟩
end
end QatlibQuantumMeasurement.Papers.RuleOfThree20
