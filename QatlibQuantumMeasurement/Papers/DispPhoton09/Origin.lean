module

public import QatlibQuantumMeasurement.Papers.DispPhoton09.SingleDistribution
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Topology.Algebra.Polynomial

/-!
# From radial modes to the Toeplitz data in (5)

We bound each Laguerre sum by its number of terms times a binomial
bound. The factorial in the displacement entry absorbs the exponential
in the index. This gives a dominating sequence for any absolutely
summable density diagonal.
-/

open Filter Topology Polynomial

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

noncomputable section

private def amp (s n : ℕ) (r : ℝ) := scale s n * (lag s n).eval (r^2)

private def bnd (s : ℕ) : ℝ := (s+1:ℝ) * Real.sqrt s.factorial * Real.sqrt (Real.exp 4)

private lemma lag_est (s n : ℕ) (r : ℝ) (h : |r| ≤ 1) :
    |(lag s n).eval (r^2)| ≤ (s+1:ℝ) * 2^(max s n) := by
  simp only [lag,assocLaguerrePoly,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc
    _ ≤ ∑ _i ∈ Finset.range (min s n + 1), (2:ℝ)^(max s n) := by
      refine Finset.sum_le_sum fun i _ => ?_
      simp only [abs_mul,abs_div,abs_pow,abs_neg,abs_one,one_pow,Nat.abs_cast]
      refine le_trans (mul_le_of_le_one_right (by positivity)
        (pow_le_one₀ (by positivity) (pow_le_one₀ (abs_nonneg _) h))) ?_
      refine le_trans (mul_le_of_le_one_left (by positivity)
        ((div_le_one (by positivity)).mpr (by exact_mod_cast Nat.factorial_pos i))) ?_
      rw [show min s n + gap s n = max s n by unfold gap;omega]
      exact_mod_cast Nat.choose_le_two_pow _ _
    _ ≤ _ := by
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast Nat.add_le_add_right (min_le_left s n) 1

private lemma amp_est (s n : ℕ) (r : ℝ) (h : |r| ≤ 1) : |amp s n r| ≤ bnd s := by
  let m := max s n
  have hs : (2:ℝ)^m / Real.sqrt m.factorial ≤ Real.sqrt (Real.exp 4) := by
    have ht := Real.sqrt_le_sqrt (Real.pow_div_factorial_le_exp 4 (by norm_num) m)
    rw [Real.sqrt_div (by positivity),show (4:ℝ)^m = ((2:ℝ)^m)^2 by
      rw [← pow_mul,Nat.mul_comm,pow_mul];norm_num,Real.sqrt_sq (by positivity)] at ht
    exact ht
  have ha : Real.sqrt (min s n).factorial ≤ Real.sqrt s.factorial :=
    Real.sqrt_le_sqrt (by exact_mod_cast Nat.factorial_le (min_le_left s n))
  rw [amp,abs_mul,scale,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul,
    abs_of_nonneg (Real.sqrt_nonneg _),Real.sqrt_div (by positivity)]
  refine (mul_le_mul_of_nonneg_left (lag_est s n r h) (by positivity)).trans ?_
  calc
    _ = (s+1:ℝ) * Real.sqrt (min s n).factorial * ((2:ℝ)^m / Real.sqrt m.factorial) := by
      unfold m;ring
    _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left ha (by positivity)) hs (by positivity)
      (by positivity)

private def weighted (s l n : ℕ) (r : ℝ) :=
  amp s n r * amp s (n+l) r * r^(gap s n + gap s (n+l) - l)

private lemma weight_est (s l n : ℕ) (r : ℝ) (h : |r| ≤ 1) :
    |weighted s l n r| ≤ bnd s ^ 2 := by
  rw [weighted,abs_mul,abs_mul,abs_pow,sq]
  refine (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) h)).trans ?_
  exact mul_le_mul (amp_est s n r h) (amp_est s (n+l) r h) (abs_nonneg _) (by unfold bnd;positivity)

private lemma cancel (s l n : ℕ) (r : ℝ) (hr : r ≠ 0) :
    Real.exp (r^2) / r^l * radial s l n r = weighted s l n r := by
  have he : l ≤ gap s n + gap s (n+l) := by unfold gap;omega
  rw [weighted,amp,amp,radial,Real.exp_neg,pow_sub₀ _ hr he]
  field_simp

private lemma weight_zero (s l n : ℕ) (h : n < s-l ∨ s < n) : weighted s l n 0 = 0 := by
  have he : gap s n + gap s (n+l) - l ≠ 0 := by unfold gap;omega
  rw [weighted,zero_pow he,mul_zero]

private lemma weight_value (n s m l : ℕ) (h : n≤s) (k : s≤m) (hm : n+l=m) :
    weighted s l n 0 = (-1:ℝ)^(s-n) * Real.sqrt (m.factorial/(n.factorial:ℝ)) /
      ((s-n).factorial * ((m-s).factorial:ℝ)) := by
  have hd : gap s n + gap s m - l = 0 := by unfold gap;omega
  have ht (a b : ℕ) : (lag a b).eval 0 = ((max a b).choose (min a b) : ℝ) := by
    rw [lag,assocLaguerrePoly_eval_zero,show min a b + gap a b = max a b by unfold gap;omega]
  have hr (i : ℕ) : 0 < Real.sqrt (i.factorial:ℝ) := by positivity
  rw [weighted,hm,hd,pow_zero,mul_one,amp,amp,show (0:ℝ)^2 = 0 by norm_num,ht,ht,
    scale,scale,min_eq_right h,max_eq_left h,min_eq_left k,max_eq_right k,
    Nat.sub_eq_zero_of_le k,pow_zero,one_mul,Nat.cast_choose _ h,Nat.cast_choose _ k,
    Real.sqrt_div (by positivity),Real.sqrt_div (by positivity),Real.sqrt_div (by positivity)]
  have ha := hr n
  have hb := hr m
  have hc := hr s
  field_simp
  simp [Real.sq_sqrt]

/-- The unscaled l-th angular mode in (3). -/
@[expose] public def mode (s l : ℕ) (c : ℕ → ℂ) (r : ℝ) :=
  ∑' n, c n * (radial s l n r:ℂ)

/-- Formula (5), first line. The uniform summable bound is derived
from the factorials and the fixed number of Laguerre terms. -/
public theorem mode_limit (s l : ℕ) (c : ℕ → ℂ) (hc : Summable (fun n => ‖c n‖)) :
    Tendsto (fun r : ℝ => (↑(Real.exp (r^2)/r^l) : ℂ) * mode s l c r) (𝓝[>] 0)
      (𝓝 (∑ n ∈ Finset.Icc (s-l) s, c n * ↑((-1:ℝ)^(s-n) *
        Real.sqrt ((n+l).factorial/(n.factorial:ℝ)) /
        ((s-n).factorial * ((n+l-s).factorial:ℝ))))) := by
  let F (r : ℝ) (n : ℕ) := c n * (weighted s l n r:ℂ)
  have ht : Tendsto (fun r => ∑' n, F r n) (𝓝[>] 0) (𝓝 (∑' n, F 0 n)) := by
    refine tendsto_tsum_of_dominated_convergence (f:=F) (g:=F 0) (hc.mul_right (bnd s ^ 2)) ?_ ?_
    · intro n
      have hv : Continuous (weighted s l n) := by
        unfold weighted amp
        fun_prop
      exact ((continuous_const.mul (Complex.continuous_ofReal.comp hv)).continuousWithinAt).tendsto
    · have hx : ∀ᶠ r : ℝ in 𝓝[>] 0, |r| ≤ 1 :=
        (continuous_abs.continuousAt.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1))
          |>.mono fun _ h => le_of_lt h).filter_mono nhdsWithin_le_nhds
      filter_upwards [hx] with r hr n
      unfold F
      rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (weight_est s l n r hr) (norm_nonneg _)
  have hv : ∑' n, F 0 n = ∑ n ∈ Finset.Icc (s-l) s, c n * (weighted s l n 0:ℂ) := by
    refine tsum_eq_sum fun n hn => ?_
    simp at hn
    simp [F,weight_zero s l n (by omega)]
  rw [hv] at ht
  have hp : (∑ n ∈ Finset.Icc (s-l) s, c n * (weighted s l n 0:ℂ)) =
      ∑ n ∈ Finset.Icc (s-l) s, c n * ↑((-1:ℝ)^(s-n) *
        Real.sqrt ((n+l).factorial/(n.factorial:ℝ)) /
          ((s-n).factorial * ((n+l-s).factorial:ℝ))) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨ha,hb⟩ := Finset.mem_Icc.mp hn
    rw [weight_value n s (n+l) l hb (by omega) rfl]
  rw [hp] at ht
  apply ht.congr'
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [mode,← tsum_mul_left]
  refine tsum_congr fun n => ?_
  unfold F
  rw [← cancel s l n r (ne_of_gt hr),Complex.ofReal_mul,mul_left_comm]

/-- Equality of the measured limit in (5) and its Toeplitz
representation, with the precise shift by l and sign. -/
public theorem mode_data (l s : ℕ) (hs : l ≤ s) (ρ : ℕ → ℕ → ℂ)
    (hc : Summable (fun n => ‖ρ (n+l) n‖)) :
    let c := fun m => if l ≤ m then
      ((-1:ℂ)^l / (l.factorial:ℂ)) * ↑(Real.sqrt (m.factorial / ((m-l).factorial:ℝ))) *
        ρ m (m-l) else 0
    Tendsto (fun r : ℝ => (↑(Real.exp (r^2)/r^l) : ℂ) *
      mode s l (fun n => ρ (n+l) n) r) (𝓝[>] 0)
      (𝓝 (∑ j ∈ Finset.range (l+1), aBinom l j * c (s+j))) := by
  intro c
  have he := mode_limit s l (fun n => ρ (n+l) n) hc
  have hi : Finset.Icc (s-l) s = Finset.Ico (s-l) (s+1) := by ext; simp
  rw [hi,Finset.sum_Ico_eq_sum_range,show s+1-(s-l) = l+1 by omega] at he
  convert he using 2
  refine Finset.sum_congr rfl (fun j hj => ?_)
  have h := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
  have hsign : (-1:ℂ)^j * (-1:ℂ)^l = (-1:ℂ)^(l-j) := by
    rw [← pow_add,show j+l = 2*j+(l-j) by omega,pow_add,pow_mul]
    norm_num
  simp only [c,aBinom,h,show l ≤ s+j by omega,ite_true,show s+j-l+l = s+j by omega,
    show s-(s+j-l) = l-j by omega,show s+j-s=j by omega,
    show s-l+j = s+j-l by omega,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_pow,
    Complex.ofReal_neg,Complex.ofReal_one,Complex.ofReal_natCast]
  rw [← hsign,Nat.cast_choose ℂ h]
  field_simp [Nat.factorial_ne_zero]

end
end QatlibQuantumMeasurement.Papers.DispPhoton09
