module

public import QatlibQuantumMeasurement.Papers.WangScholz19.Cutoff
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# One-sided coverage directly on the records of the POVM

The binomial transform follows by summing over the independent
outcome strings. The likelihood-ratio argument uses the largest
rejected count. It does not assume that the counts of different
effects are independent.
-/

namespace QatlibQuantumMeasurement.Papers.WangScholz19

noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I] {n : ℕ}

def mass (p : I → ℝ) (w : Fin n → I) := ∏ j, p (w j)

def hits (S : Finset I) (w : Fin n → I) :=
  (Finset.univ.filter (fun j => w j ∈ S)).card

/-- Binomial transform for one outcome, or a union of outcomes. -/
theorem binomial_transform (n : ℕ) (p : I → ℝ) (hs : ∑ i, p i = 1) (S : Finset I) (a b : ℝ) :
    ∑ w : Fin n → I, mass p w * (a^(hits S w) * b^(n-hits S w)) =
      ((∑ i ∈ S, p i)*a + (1-∑ i ∈ S, p i)*b)^n := by
  let f := fun i => if i ∈ S then a else b
  have he (w : Fin n → I) : ∏ j, f (w j) = a^(hits S w) * b^(n-hits S w) := by
    have h := Finset.card_filter_add_card_filter_not (s:=Finset.univ) (fun j => w j ∈ S)
    rw [Finset.card_univ,Fintype.card_fin] at h
    unfold f hits
    rw [Finset.prod_ite,Finset.prod_const,Finset.prod_const]
    congr 2
    omega
  have h1 : ∑ i, p i * f i = (∑ i ∈ S, p i)*a + (1-∑ i ∈ S, p i)*b := by
    have ht : ∑ i ∈ Finset.univ \ S, p i = 1 - ∑ i ∈ S, p i := by
      rw [eq_sub_iff_add_eq,Finset.sum_sdiff (Finset.subset_univ _),hs]
    simp only [f,mul_ite]
    rw [Finset.sum_ite]
    simp only [Finset.filter_mem_eq_inter,Finset.univ_inter,← Finset.sum_mul]
    rw [show Finset.univ.filter (fun i => i ∉ S) = Finset.univ \ S by ext; simp,ht]
  simp_rw [← he,mass,← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => I) (fun _ i => p i * f i)]
  simp [h1]

variable (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
  (S : Finset I)

include hp hs in
/-- Appendix A, for the cutoff determined at a fixed count k<n. -/
theorem tail_at_root {k : ℕ} (hk : k < n) {ε q : ℝ}
    (he : 0 < ε) (h : Root n k ε q) (hf : q < ∑ i ∈ S, p i) :
    (∑ w : Fin n → I, if hits S w ≤ k then mass p w else 0) ≤ ε := by
  let x := (k:ℝ)/n
  let a := x/q
  let b := (1-x)/(1-q)
  let r := ∑ i ∈ S, p i
  have hr : r ≤ 1 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.subset_univ S) (f:=p) (fun i _ _ => hp i)).trans hs.le
  have hr' : 0 ≤ r := Finset.sum_nonneg (fun i _ => hp i)
  have hx : 0 ≤ x := by unfold x; positivity
  have hx' : x < q := h.1
  have hq : 0 < q := hx.trans_lt hx'
  have hu : 0 < 1-q := sub_pos.mpr h.2.1
  have ha : 0 ≤ a := div_nonneg hx hq.le
  have ha' : a ≤ 1 := (div_le_one hq).mpr hx'.le
  have hb : 1 ≤ b := (one_le_div hu).mpr (by linarith)
  have hb' : 0 ≤ b := by linarith
  have hm : r*a + (1-r)*b ≤ 1 := by
    have he : q*a + (1-q)*b = 1 := by
      unfold a b
      field_simp
      ring
    have hqr : q < r := hf
    nlinarith [mul_nonneg (sub_nonneg.mpr hqr.le) (sub_nonneg.mpr (ha'.trans hb))]
  have ht (m : ℕ) (hl : m ≤ k) : 1 ≤ ε * (a^m * b^(n-m)) := by
    have hy : ε * (a^k * b^(n-k)) = 1 := by rw [← mul_assoc]; exact h.weight hk he
    rw [← hy]
    exact mul_le_mul_of_nonneg_left (mul_le_mul (pow_le_pow_of_le_one ha ha' hl)
      (pow_le_pow_right₀ hb (Nat.sub_le_sub_left hl n)) (pow_nonneg hb' _) (pow_nonneg ha _)) he.le
  calc
    _ ≤ ∑ w : Fin n → I, ε * (mass p w * (a^hits S w * b^(n-hits S w))) := by
      refine Finset.sum_le_sum fun w _ => ?_
      have hw : 0 ≤ mass p w := Finset.prod_nonneg fun _ _ => hp _
      split
      · rename_i hw'
        rw [mul_left_comm]
        exact le_mul_of_one_le_right hw (ht _ hw')
      · positivity
    _ ≤ ε := by
      rw [← Finset.mul_sum,binomial_transform _ _ hs]
      exact mul_le_of_le_one_right he.le
        (pow_le_one₀ (add_nonneg (mul_nonneg hr' ha) (mul_nonneg (sub_nonneg.mpr hr) hb')) hm)

/-- One threshold per count below n, with a specified endpoint
convention for the all-success record. -/
def Upper (n : ℕ) (ε : ℝ) (q : ℕ → ℝ) := q n = 1 ∧ ∀ k < n, Root n k ε (q k)

include hp hs in
/-- One-sided error control including saturated and empty groups. -/
theorem one_sided {ε : ℝ} (he : 0 < ε) {q : ℕ → ℝ} (hq : Upper n ε q) :
    (∑ w : Fin n → I, if q (hits S w) < ∑ i ∈ S, p i then mass p w else 0) ≤ ε := by
  let T := (Finset.range n).filter fun k => q k < ∑ i ∈ S, p i
  have hm (w : Fin n → I) (h : q (hits S w) < ∑ i ∈ S, p i) : hits S w ∈ T := by
    have hle : hits S w ≤ n := by
      unfold hits
      simpa using Finset.card_filter_le Finset.univ (fun j => w j ∈ S)
    have hne : hits S w ≠ n := by
      intro hsat
      rw [hsat,hq.1] at h
      exact (not_lt.mpr ((Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ S) (f:=p) (fun i _ _ => hp i)).trans hs.le)) h
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hle.lt_of_ne hne),h⟩
  by_cases hn : T.Nonempty
  · let k := T.max' hn
    obtain ⟨hk,hf⟩ := Finset.mem_filter.mp (T.max'_mem hn)
    have hk' : k < n := Finset.mem_range.mp hk
    refine le_trans ?_ (tail_at_root p hp hs S hk' he (hq.2 k hk') hf)
    refine Finset.sum_le_sum fun w _ => ?_
    have hw : 0 ≤ mass p w := Finset.prod_nonneg fun _ _ => hp _
    split
    · rename_i h
      rw [ite_eq_left (show hits S w ≤ k from Finset.le_max' _ _ (hm w h))]
    · split <;> first | exact hw | exact le_rfl
  · rw [Finset.sum_eq_zero]
    · exact he.le
    · intro w _
      exact ite_eq_right (fun h => hn ⟨_,hm w h⟩)

end
end QatlibQuantumMeasurement.Papers.WangScholz19
