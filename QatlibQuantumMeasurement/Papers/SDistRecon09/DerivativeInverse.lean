module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Differential reconstruction for |λ| < 1/2

Section 4.4 of arXiv:0909.3416v1. We use the polynomial expansion (15)
so λ=0 is included without a separate limiting argument. For each fixed
offset k, a m denotes the entry ρ_{m+k,m}. The binomial transform of the
rescaled entries is inverted by an absolutely convergent double sum.
-/

open Finset
open scoped Topology NNReal ENNReal

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SDistRecon09

/-- Weight of a density coefficient after factoring the angular order k
out of the finite polynomial in (15). -/
noncomputable def fockWeight (k m : ℕ) : ℝ :=
  Real.sqrt (((m+k).factorial : ℝ) / m.factorial)

/-- The binomial form of the rescaled data in Eq. (26).
Terms with m below p vanish. -/
noncomputable def binomialMode (k : ℕ) (z : ℂ) (a : ℕ → ℂ) (p : ℕ) : ℂ :=
  ∑' m : ℕ, ((m.choose p : ℂ) * z^(m-p)) * (a m * (fockWeight k m : ℂ))

private lemma fac_pos (n : ℕ) : 0 < (n.factorial : ℝ) := by exact_mod_cast n.factorial_pos

private lemma weight_bound (k m : ℕ) (a : ℂ) (ha : ‖a‖ ≤ 1) :
    ‖a * fockWeight k m‖ ≤ k.factorial * ((m : ℝ)+1)^k := by
  have hp := fac_pos m
  have hm : (m.factorial : ℝ) ≤ (m+k).factorial := by
    exact_mod_cast Nat.factorial_le (show m ≤ m+k by omega)
  have he : ((m+k).factorial : ℝ) / m.factorial = k.factorial * ((m+k).choose k : ℝ) := by
    apply (div_eq_iff hp.ne').mpr
    have h := Nat.add_choose_mul_factorial_mul_factorial m k
    norm_cast
    exact h.symm.trans (by ring)
  have h1 : (1 : ℝ) ≤ (m+k).factorial / (m.factorial : ℝ) := (one_le_div hp).mpr hm
  have hle : ((m+k).choose k : ℝ) ≤ ((m : ℝ)+1)^k := by
    have h := Nat.choose_le_sub_pow (m+k) k
    rw [show m+k+1-k=m+1 by omega] at h
    exact_mod_cast h
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (show 0 ≤ fockWeight k m from Real.sqrt_nonneg _)]
  refine (mul_le_of_le_one_left (Real.sqrt_nonneg _) ha).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hle (fac_pos k).le)
  rw [← he]
  exact (Real.sqrt_le_iff).mpr ⟨by positivity, le_self_pow₀ h1 (by decide)⟩

private lemma polynomial_geometric (d : ℕ) {r : ℝ} (hr : 0 < r) (hr' : r < 1) :
    Summable (fun m : ℕ => ((m:ℝ)+1)^d * r^m) := by
  have hn : ‖r‖ < 1 := by rwa [Real.norm_of_nonneg hr.le]
  have hm := summable_pow_mul_geometric_of_norm_lt_one (r := r) d hn
  have h := (summable_nat_add_iff (f := fun m : ℕ => (m:ℝ)^d * r^m) 1).mpr hm
  refine (h.mul_right r⁻¹).congr fun m => ?_
  simp only [Nat.cast_add, Nat.cast_one, pow_succ]
  field_simp

private lemma triangular (F : ℕ → ℕ → ℂ) (K : ℝ) (d : ℕ)
    {r : ℝ} (hr : 0 < r) (hr' : r < 1/2) (hK : 0 ≤ K)
    (h : ∀ m p, ‖F m p‖ ≤ m.choose p * (K * ((m:ℝ)+1)^d * r^m)) :
    Summable (Function.uncurry F) := by
  let B := fun m : ℕ => K * ((m:ℝ)+1)^d * r^m
  let G := fun q : ℕ × ℕ => (q.1.choose q.2 : ℝ) * B q.1
  have hz (m p : ℕ) (hp : p ∉ range (m+1)) : G (m,p) = 0 := by
    simp only [mem_range] at hp
    simp [G, Nat.choose_eq_zero_of_lt (show m < p by omega)]
  have hg : Summable G := by
    apply (summable_prod_of_nonneg (show 0 ≤ G from fun q => by
      change 0 ≤ (q.1.choose q.2 : ℝ) * B q.1
      unfold B
      positivity)).mpr
    refine ⟨fun m => summable_of_ne_finset_zero (hz m), ?_⟩
    refine ((polynomial_geometric d (by positivity : 0 < 2*r) (by linarith)).mul_left K).congr
      fun m => ?_
    rw [tsum_eq_sum (hz m)]
    simp only [G, ← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, B]
    push_cast
    rw [mul_pow]
    ring
  exact hg.of_norm_bounded (fun q => h q.1 q.2)

private noncomputable def invTerm (n : ℕ) (z : ℂ) (p : ℕ) :=
  (p.choose n : ℂ) * (-z)^(p-n)

private lemma binomial_cancel (n m : ℕ) (z b : ℂ) :
    (∑' p : ℕ, invTerm n z p * ((m.choose p * z^(m-p)) * b)) =
      if m=n then b else 0 := by
  rw [tsum_eq_sum (s := range (m+1)) (fun p hp => by
    simp only [mem_range] at hp
    simp [Nat.choose_eq_zero_of_lt (show m < p by omega)])]
  by_cases h : n ≤ m
  · rw [show m+1 = n+(m-n+1) by omega, sum_range_add]
    have hz (p : ℕ) (hp : p ∈ range n) : invTerm n z p = 0 := by
      simp [invTerm, Nat.choose_eq_zero_of_lt (mem_range.mp hp)]
    rw [sum_eq_zero (fun p hp => by rw [hz p hp, zero_mul]), zero_add]
    calc
      _ = (m.choose n : ℂ) * ((-z) + z)^(m-n) * b := by
        rw [add_pow, Finset.mul_sum, Finset.sum_mul]
        refine sum_congr rfl fun i _ => ?_
        have he : (m.choose (n+i) : ℂ) * ((n+i).choose n : ℂ) =
            m.choose n * ((m-n).choose i : ℂ) := by
          exact_mod_cast (show m.choose (n+i) * (n+i).choose n =
            m.choose n * (m-n).choose i by rw [Nat.choose_mul (by omega), Nat.add_sub_cancel_left])
        rw [invTerm, Nat.add_sub_cancel_left, ← Nat.sub_sub]
        linear_combination ((-z)^i * z^(m-n-i) * b) * he
      _ = _ := by
        by_cases he : m=n
        · simp [he]
        · simp [he, zero_pow (show m-n ≠ 0 by omega)]
  · rw [ite_eq_right (by omega : m ≠ n)]
    refine sum_eq_zero fun p hp => ?_
    simp only [mem_range] at hp
    simp [invTerm, Nat.choose_eq_zero_of_lt (show p < n by omega)]

/-- Inversion of (26) at every offset, including z=0. The geometric
domination controls the entire double sum for any bounded density entries. -/
theorem binomial_inverse_eq26 (k n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/2)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) :
    HasSum (fun p : ℕ => (p.choose n : ℂ) * (-z)^(p-n) * binomialMode k z a p)
      (a n * (fockWeight k n : ℂ)) := by
  let r := (‖z‖ + 1/2)/2
  have hr : 0 < r := by unfold r; positivity
  have hr' : r < 1/2 := by unfold r; linarith
  have hzr : ‖z‖ ≤ r := by unfold r; linarith
  let F := fun m p : ℕ => invTerm n z p * ((m.choose p * z^(m-p)) * (a m * fockWeight k m))
  have hf : Summable (Function.uncurry F) := by
    refine triangular F ((k.factorial:ℝ) / r^n) (n+k) hr hr' (by positivity) ?_
    intro m p
    by_cases hnp : n ≤ p
    · by_cases hpm : p ≤ m
      · have hp : (p.choose n : ℝ) ≤ ((m:ℝ)+1)^n := by
          exact_mod_cast (Nat.choose_le_pow p n).trans (Nat.pow_le_pow_left (by omega : p ≤ m+1) n)
        have hzpow : ‖z‖^(p-n) * ‖z‖^(m-p) ≤ r^m/r^n := by
          rw [le_div_iff₀ (by positivity : 0 < r^n), ← pow_add]
          exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hzr _)
            (pow_nonneg hr.le n)).trans_eq (by rw [← pow_add, show p-n+(m-p)+n=m by omega])
        simp only [F, invTerm, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
        have hw := weight_bound k m (a m) (ha m)
        simp only [norm_mul] at hw
        rw [pow_add]
        calc
          _ = (m.choose p : ℝ) * ((p.choose n : ℝ) * (‖z‖^(p-n) * ‖z‖^(m-p)) *
              (‖a m‖ * ‖(fockWeight k m : ℂ)‖)) := by ring
          _ ≤ (m.choose p : ℝ) * (((m:ℝ)+1)^n * (r^m/r^n) *
              (k.factorial * ((m:ℝ)+1)^k)) := by gcongr
          _ = _ := by ring
      · simp [F, Nat.choose_eq_zero_of_lt (lt_of_not_ge hpm)]
    · simp [F, invTerm, Nat.choose_eq_zero_of_lt (lt_of_not_ge hnp)]
      positivity
  have he (p : ℕ) : (p.choose n : ℂ) * (-z)^(p-n) * binomialMode k z a p =
      ∑' m, F m p := by rw [binomialMode, ← tsum_mul_left]; rfl
  simp_rw [he]
  have hs : Summable fun p => ∑' m, F m p := hf.prod_symm.prod
  apply hs.hasSum_iff.mpr
  rw [hf.tsum_comm, tsum_eq_single n]
  · simpa [F] using binomial_cancel n n z (a n * fockWeight k n)
  · intro m hm
    simpa [F, hm] using binomial_cancel n m z (a m * fockWeight k m)

private lemma derivative_coeff (e : ℕ → ℕ) (he : Function.Injective e)
    (c : ℕ → ℂ) (f : ℝ → ℂ) (R : ℝ) (hR : 0 < R)
    (hf : ∀ t : ℝ, |t| ≤ R → HasSum (fun p => (t : ℂ)^e p * c p) (f t)) (p : ℕ) :
    iteratedDeriv (e p) f 0 = ((e p).factorial : ℂ) * c p := by
  classical
  let b := Function.extend e c (fun _ => (0 : ℂ))
  let S : FormalMultilinearSeries ℝ ℝ ℂ := fun n => ContinuousMultilinearMap.mkPiRing ℝ (Fin n) (b n)
  have hout (i : ℕ) (hi : i ∉ Set.range e) : b i = 0 :=
    Function.extend_apply' c _ _ hi
  have hin (i : ℕ) : b (e i) = c i := he.extend_apply _ _ i
  have heval (n : ℕ) (t : ℝ) : S n (fun _ => t) = (t : ℂ)^n * b n := by
    simp [S, ContinuousMultilinearMap.mkPiRing_apply, Complex.real_smul]
  have hex (t : ℝ) (ht : |t| ≤ R) :
      HasSum (fun n => S n (fun _ => t)) (f t) := by
    rw [← he.hasSum_iff (fun i hi => by rw [heval, hout i hi, mul_zero])]
    simpa only [Function.comp_def, heval, hin] using hf t ht
  let r : ℝ≥0 := ⟨R, hR.le⟩
  have hs : HasFPowerSeriesOnBall f S 0 r := by
    refine ⟨S.le_radius_of_summable ?_, by exact_mod_cast (show 0 < r from hR), ?_⟩
    · have hm := (hex R (le_of_eq (abs_of_pos hR))).summable.norm
      refine hm.congr fun n => ?_
      rw [heval, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le]
      simp only [S, ContinuousMultilinearMap.norm_mkPiRing, r]
      exact mul_comm _ _
    · intro t ht
      rw [Metric.mem_eball, edist_eq_enorm_sub, sub_zero, ← ofReal_norm,
        ENNReal.ofReal_lt_coe_iff (norm_nonneg _)] at ht
      rw [zero_add]
      rw [Real.norm_eq_abs] at ht
      exact hex t ht.le
  rw [iteratedDeriv_eq_iteratedFDeriv, ← hs.factorial_smul, heval, hin]
  simp

/-- Equations (14)–(15) without any inverse powers of the parameter.
The inverse of fockWeight is √(m!/(m+k)!). -/
noncomputable def polynomialKernel (k m : ℕ) (z : ℂ) (r : ℝ) : ℂ :=
  (fockWeight k m : ℂ)⁻¹ * (1-z)^(k+1) * Complex.exp (-(1-z)*r^2) * r^k *
    ∑ p ∈ range (m+1), z^(m-p) / p.factorial * (m+k).choose (m-p) * (1-z)^(2*p) * r^(2*p)

/-- The mode in (16) for complex parameters, including the Q-function
case through the polynomial definition in (15). -/
noncomputable def analyticMode (k : ℕ) (z : ℂ) (a : ℕ → ℂ) (r : ℝ) : ℂ :=
  ∑' m, a m * polynomialKernel k m z r

private lemma weight_pos (k m : ℕ) : 0 < fockWeight k m :=
  Real.sqrt_pos.mpr (div_pos (fac_pos _) (fac_pos _))

private lemma factorial_ratio (k m p : ℕ) (hp : p ≤ m) :
    (fockWeight k m : ℂ)⁻¹ * (↑((m+k).choose (m-p)) : ℂ) / p.factorial =
      fockWeight k m * (m.choose p : ℂ) / (p+k).factorial := by
  have he : (fockWeight k m : ℂ)^2 * (m.factorial : ℂ) = (m+k).factorial := by
    rw [← Complex.ofReal_pow, fockWeight, Real.sq_sqrt (div_pos (fac_pos _) (fac_pos _)).le]
    push_cast
    exact div_mul_cancel₀ _ (by exact_mod_cast (fac_pos m).ne')
  have h₁ : (↑(m.choose p) : ℂ) * p.factorial * (m-p).factorial = m.factorial := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hp
  have h₂ : (↑((m+k).choose (m-p)) : ℂ) * (m-p).factorial * (p+k).factorial =
      (m+k).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show m-p ≤ m+k by omega)
    rw [show m+k-(m-p)=p+k by omega] at h
    exact_mod_cast h
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  have hw : (fockWeight k m : ℂ) ≠ 0 := by exact_mod_cast (weight_pos k m).ne'
  apply mul_right_cancel₀ (hf (m-p))
  field_simp [hf p, hf (p+k)]
  linear_combination h₂ - he - (fockWeight k m : ℂ)^2 * h₁

private noncomputable def seriesTerm (k : ℕ) (z : ℂ) (a : ℕ → ℂ)
    (r : ℝ) (m p : ℕ) : ℂ :=
  (r : ℂ)^(2*p+k) * (1-z)^(2*p+k+1) / (p+k).factorial *
    (((m.choose p : ℂ) * z^(m-p)) * (a m * fockWeight k m))

private lemma series_row (k : ℕ) (z : ℂ) (a : ℕ → ℂ) (r : ℝ) (m : ℕ) :
    ∑' p, seriesTerm k z a r m p =
      Complex.exp ((1-z)*r^2) * (a m * polynomialKernel k m z r) := by
  rw [tsum_eq_sum (s := range (m+1)) (fun p hp => by
    simp only [mem_range] at hp
    simp [seriesTerm, Nat.choose_eq_zero_of_lt (show m < p by omega)])]
  unfold polynomialKernel
  simp only [Finset.mul_sum]
  refine sum_congr rfl fun p hp => ?_
  have h := factorial_ratio k m p (Nat.le_of_lt_succ (mem_range.mp hp))
  have hc : Complex.exp ((1-z)*r^2) * Complex.exp (-(1-z)*r^2) = 1 := by
    rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  let C := (1-z)^(2*p+k+1) * (r:ℂ)^(2*p+k) * z^(m-p) * a m
  calc
    _ = C * ((fockWeight k m : ℂ) * m.choose p / (p+k).factorial) := by unfold seriesTerm C; ring
    _ = C * ((fockWeight k m : ℂ)⁻¹ * (m+k).choose (m-p) / p.factorial) *
        (Complex.exp ((1-z)*r^2) * Complex.exp (-(1-z)*r^2)) := by rw [h,hc,mul_one]
    _ = _ := by unfold C; ring

private lemma series_summable (k : ℕ) (z : ℂ) (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1)
    (r s : ℝ) (hs : 0 < s) (hs' : s < 1/2) (hz : ‖z‖ ≤ s)
    (hr : ‖1-z‖^2 * |r|^2 ≤ s) :
    Summable (Function.uncurry (seriesTerm k z a r)) := by
  refine triangular _ (|r|^k * ‖1-z‖^(k+1) * k.factorial) k hs hs' (by positivity) ?_
  intro m p
  by_cases hp : p ≤ m
  · have hf : 1 ≤ ((p+k).factorial : ℝ) := by exact_mod_cast (p+k).factorial_pos
    have hw := weight_bound k m (a m) (ha m)
    have hpow : (‖1-z‖^2 * |r|^2)^p * ‖z‖^(m-p) ≤ s^m := by
      calc
        _ ≤ s^p * s^(m-p) := by gcongr
        _ = s^m := by rw [← pow_add, Nat.add_sub_of_le hp]
    unfold seriesTerm
    rw [norm_mul, norm_div, norm_mul, norm_pow, norm_pow, Complex.norm_natCast,
      Complex.norm_real, Real.norm_eq_abs, norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
    refine (mul_le_mul_of_nonneg_right
      (div_le_self (by positivity) hf) (by positivity)).trans ?_
    calc
      _ = m.choose p * (|r|^k * ‖1-z‖^(k+1) * ‖a m * fockWeight k m‖ *
          ((‖1-z‖^2 * |r|^2)^p * ‖z‖^(m-p))) := by ring
      _ ≤ m.choose p * (|r|^k * ‖1-z‖^(k+1) * (k.factorial * ((m:ℝ)+1)^k) * s^m) := by
        gcongr
      _ = _ := by ring
  · simp [seriesTerm, Nat.choose_eq_zero_of_lt (lt_of_not_ge hp)]

/-- The Gaussian factor in the derivative observations in (22)–(27). -/
noncomputable def dampedMode (k : ℕ) (z : ℂ) (a : ℕ → ℂ) (r : ℝ) : ℂ :=
  Complex.exp ((1-z)*r^2) * analyticMode k z a r

private lemma derivative_data (k : ℕ) (z : ℂ) (hz : ‖z‖ < 1/2)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) (p : ℕ) :
    iteratedDeriv (2*p+k) (dampedMode k z a) 0 =
      (↑(2*p+k).factorial : ℂ) * ((1-z)^(2*p+k+1) / (p+k).factorial * binomialMode k z a p) := by
  let s := (‖z‖ + 1/2) / 2
  have hs : 0 < s := by unfold s; positivity
  have hs' : s < 1/2 := by unfold s; linarith
  have hzs : ‖z‖ ≤ s := by unfold s; linarith
  let R := min 1 (s / (‖1-z‖^2 + 1))
  have hR : 0 < R := by unfold R; positivity
  refine derivative_coeff (fun i => 2*i+k) (fun u v h => by dsimp only at h; omega)
    (fun i => (1-z)^(2*i+k+1) / (i+k).factorial * binomialMode k z a i)
    (dampedMode k z a) R hR ?_ p
  intro r hr
  have hr' : ‖1-z‖^2 * |r|^2 ≤ s := by
    have h := (le_min_iff.mp hr).2
    rw [le_div_iff₀ (by positivity)] at h
    have hsq : |r|^2 ≤ |r| := pow_le_of_le_one (abs_nonneg _) (le_min_iff.mp hr).1 (by decide)
    linarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg ‖1-z‖), abs_nonneg r]
  have h := series_summable k z a ha r s hs hs' hzs hr'
  have hsum : HasSum (fun i => ∑' m, seriesTerm k z a r m i) (dampedMode k z a r) := by
    apply h.prod_symm.prod.hasSum_iff.mpr
    change (∑' i, ∑' m, seriesTerm k z a r m i) = _
    rw [h.tsum_comm]
    simp_rw [series_row, tsum_mul_left]
    rfl
  refine hsum.congr_fun fun i => ?_
  simp only [seriesTerm, binomialMode, tsum_mul_left]
  ring

/-- The actual infinite reconstruction series in (27). Its factorial
prefactor is 1/fockWeight, i.e. √(n!/(n+k)!). The binomial coefficient
kills the indices p<n. No derivative or series interchange is a premise. -/
theorem derivative_inverse_eq27 (k n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/2)
    (a : ℕ → ℂ) (ha : ∀ m, ‖a m‖ ≤ 1) :
    HasSum (fun p : ℕ =>
      (fockWeight k n : ℂ)⁻¹ * (p.choose n : ℂ) *
      ((p+k).factorial / ((2*p+k).factorial : ℂ)) *
      ((-z)^(p-n) / (1-z)^(2*p+k+1)) *
      iteratedDeriv (2*p+k) (dampedMode k z a) 0) (a n) := by
  have hw : (fockWeight k n : ℂ) ≠ 0 := by exact_mod_cast (weight_pos k n).ne'
  have hd : 1-z ≠ 0 := sub_ne_zero.mpr (by
    intro h
    rw [← h, norm_one] at hz
    norm_num at hz)
  have hi := (binomial_inverse_eq26 k n z hz a ha).mul_left (↑(fockWeight k n) : ℂ)⁻¹
  rw [mul_comm (a n), inv_mul_cancel_left₀ hw] at hi
  refine hi.congr_fun fun p => ?_
  rw [derivative_data k z hz a ha p]
  have hf (j : ℕ) : (j.factorial : ℂ) ≠ 0 := by exact_mod_cast j.factorial_ne_zero
  field_simp [hf (p+k), hf (2*p+k)]

end QatlibQuantumMeasurement.Papers.SDistRecon09
