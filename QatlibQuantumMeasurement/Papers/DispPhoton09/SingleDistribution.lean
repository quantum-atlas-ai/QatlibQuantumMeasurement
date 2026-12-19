module

public import QatlibQuantumMeasurement.Papers.DispPhoton09.Generating

/-!
# Reconstruction from one distribution on finite support

Section 4.3 of arXiv:0910.3571v1 assumes a finite density matrix.
We construct the upper triangular system of (10) and (12) directly
from (3). The Laguerre product has exact degree n + s + ⌊l/2⌋ after
removing the Gaussian and, for odd l, one power of the radius.
-/

open Polynomial

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

noncomputable section

@[expose] public def gap (s n : ℕ) := s-n+(n-s)

/-- Signed factorial factor of a displacement entry. -/
@[expose] public def scale (s n : ℕ) :=
  (-1:ℝ)^(s-n) * Real.sqrt ((min s n).factorial / ((max s n).factorial:ℝ))

@[expose] public def lag (s n : ℕ) := assocLaguerrePoly (gap s n) (min s n)

/-- The radial product in (3), with m=n+l. -/
@[expose] public def radial (s l n : ℕ) (r : ℝ) :=
  Real.exp (-(r^2)) * (scale s n * scale s (n+l)) *
  r^(gap s n + gap s (n+l)) * ((lag s n).eval (r^2) * (lag s (n+l)).eval (r^2))

/-- The polynomial multiplying exp(−r²) r^(l mod 2). -/
@[expose] public def profile (s l n : ℕ) : Polynomial ℝ :=
  C (scale s n * scale s (n+l)) * X^((gap s n + gap s (n+l))/2) *
    (lag s n * lag s (n+l))

private lemma parity (s l n : ℕ) :
    l%2 + 2*((gap s n + gap s (n+l))/2) = gap s n + gap s (n+l) := by
  unfold gap
  omega

/-- The simple rescaling x=r² in both cases of Section 4.3. -/
public theorem radial_profile (s l n : ℕ) (r : ℝ) :
    radial s l n r = Real.exp (-(r^2)) * r^(l%2) * (profile s l n).eval (r^2) := by
  simp only [radial,profile,eval_mul,eval_C,eval_pow,eval_X]
  conv_lhs => rw [← parity s l n,pow_add,pow_mul]
  ring

private lemma lag_degree (s n : ℕ) : (lag s n).natDegree = min s n := by
  refine natDegree_eq_of_le_of_coeff_ne_zero ?_ ?_
  · unfold lag assocLaguerrePoly
    apply natDegree_sum_le_of_forall_le
    intro i hi
    exact (natDegree_C_mul_le _ _).trans (by rw [natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp hi))
  · rw [lag,(assocLaguerrePoly_coeff_top_ne_zero _ _).1]
    exact div_ne_zero (by simp) (by exact_mod_cast Nat.factorial_ne_zero _)

private lemma scale_ne (s n : ℕ) : scale s n ≠ 0 := by
  unfold scale
  exact mul_ne_zero (by simp) (Real.sqrt_pos_of_pos (by positivity)).ne'

private lemma profile_degree (s l n : ℕ) :
    (profile s l n).natDegree = n+s+l/2 ∧ profile s l n ≠ 0 := by
  have h := mul_ne_zero (scale_ne s n) (scale_ne s (n+l))
  have he (k) : lag s k ≠ 0 := (assocLaguerrePoly_coeff_top_ne_zero _ _).2
  have hx : X^((gap s n + gap s (n+l))/2) ≠ (0 : Polynomial ℝ) := pow_ne_zero _ X_ne_zero
  unfold profile
  refine ⟨?_,mul_ne_zero (mul_ne_zero (C_ne_zero.mpr h) hx) (mul_ne_zero (he _) (he _))⟩
  rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr h) hx) (mul_ne_zero (he _) (he _)),
    natDegree_C_mul h,natDegree_mul (he _) (he _),natDegree_X_pow,lag_degree,lag_degree]
  unfold gap
  omega

/-- Matrix of derivatives in (10) and (12), using the same indexing for
both parities. -/
@[expose] public def singleSystem (s l p n : ℕ) : ℂ :=
  ((p+s+l/2).factorial:ℂ) * ((profile s l n).coeff (p+s+l/2) : ℝ)

/-- Upper triangularity and the nonvanishing of every pivot follow
from the leading coefficient, even for s>0. -/
public theorem single_pivots (s l : ℕ) :
    InfUpper (singleSystem s l) ∧ ∀ n, singleSystem s l n n ≠ 0 := by
  constructor
  · intro p n hn
    have hd := (profile_degree s l n).1
    simp [singleSystem,coeff_eq_zero_of_natDegree_lt (show
      (profile s l n).natDegree < p+s+l/2 by omega)]
  · intro n
    obtain ⟨hd,hp⟩ := profile_degree s l n
    have h : (profile s l n).coeff (n+s+l/2) ≠ 0 := by
      rw [← hd]
      exact leadingCoeff_ne_zero.mpr hp
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _) (by exact_mod_cast h)

/-- Analytic continuation in the scaled coordinate x from the finite
radial mode. Here c n is the matrix entry ρ(n+l,n). -/
@[expose] public def scaled (s l N : ℕ) (c : ℕ → ℂ) : Polynomial ℂ :=
  ∑ n ∈ Finset.range N, C (c n) * (profile s l n).map Complex.ofRealHom

/-- Link to the measured radial Fourier mode, valid also at r=0
without dividing by the odd factor. -/
public theorem scaled_eval (s l N : ℕ) (c : ℕ → ℂ) (r : ℝ) :
    (∑ n ∈ Finset.range N, c n * radial s l n r) =
      (Real.exp (-(r^2)) * r^(l%2) : ℝ) * (scaled s l N c).eval ((r^2:ℝ):ℂ) := by
  simp only [scaled,eval_finsetSum,Finset.mul_sum,eval_mul,eval_C]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [radial_profile,Complex.ofReal_mul]
  have he := Polynomial.eval_map_apply (p:=profile s l n) Complex.ofRealHom (r^2)
  rw [show ((profile s l n).map Complex.ofRealHom).eval ((r^2:ℝ):ℂ) =
    ((profile s l n).eval (r^2) : ℝ) from he]
  ring

private lemma finite_inverse (A : ℕ → ℕ → ℂ) (hA : InfUpper A) (h : ∀ n, A n n ≠ 0)
    (c : ℕ → ℂ) (N j : ℕ) (hj : j<N) :
    (∑ p ∈ Finset.range N, infInv A j p * ∑ k ∈ Finset.range N, A p k * c k) = c j := by
  obtain ⟨hb,_,he,_⟩ := infInv_two_sided_inverse hA h
  simp_rw [Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  have hv (k) (hk : k ∈ Finset.range N) :
      (∑ p ∈ Finset.range N, infInv A j p * A p k) = infId j k := by
    rw [← he,infMul]
    symm
    apply Finset.sum_subset
    · intro i hi
      exact Finset.mem_range.mpr (lt_of_le_of_lt (Finset.mem_Icc.mp hi).2 (Finset.mem_range.mp hk))
    · intro i _ hn
      by_cases hi : i < j
      · rw [hb _ _ hi,zero_mul]
      · rw [hA _ _ (show k < i by simp at hn;omega),mul_zero]
  simp_rw [← Finset.sum_mul]
  refine (Finset.sum_congr rfl (fun k hk => congrArg (· * c k) (hv k hk))).trans ?_
  simp [infId,ite_mul,hj]

/-- Equations (10) and (12) on finite support, for arbitrary s and l.
The sum truncates because the derivatives above the last degree vanish. -/
public theorem single_reconstruction (s l N : ℕ) (c : ℕ → ℂ) (j : ℕ) (hj : j<N) :
    ∑ p ∈ Finset.range N, infInv (singleSystem s l) j p *
      iteratedDeriv (p+s+l/2) (fun x => (scaled s l N c).eval x) 0 = c j := by
  obtain ⟨ha,hn⟩ := single_pivots s l
  refine Eq.trans ?_ (finite_inverse _ ha hn c N j hj)
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [polynomial_derivative,scaled,finsetSum_coeff,Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [coeff_C_mul,coeff_map]
  simp only [singleSystem,Complex.ofRealHom_eq_coe]
  ring

end
end QatlibQuantumMeasurement.Papers.DispPhoton09
