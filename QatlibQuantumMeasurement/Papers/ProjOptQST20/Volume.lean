module

public import QatlibQuantumMeasurement.Papers.ProjOptQST20.ProjectorOverlap
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.LinearCombination

/-!
# Volume and repetition cost

The trace Gram matrix is positive semidefinite even when a quorum
is dependent. Equal diagonal lengths fix its mean eigenvalue.
-/

open Matrix Finset
open scoped ComplexOrder
namespace QatlibQuantumMeasurement.Papers.ProjOptQST20
noncomputable section
variable {n m : ℕ}
local notation "M" => Matrix (Fin n) (Fin n) ℂ

private lemma optimal {A : Matrix (Fin m) (Fin m) ℂ} (ha : A.PosSemidef)
    (hm : 0<m) (r : ℝ) (hd : ∀ i, A i i = ↑r) :
    Real.sqrt A.det.re ≤ Real.sqrt (r^m) ∧
    (Real.sqrt A.det.re = Real.sqrt (r^m) ↔ ∀ i j, i ≠ j → A i j=0) := by
  let t := ha.isHermitian.eigenvalues
  have h0 (i : Fin m) (_ : i ∈ univ) : 0 ≤ t i := ha.eigenvalues_nonneg i
  have hr : 0 ≤ r := by
    have h := ha.diag_nonneg (i:=⟨0,hm⟩)
    rw [hd] at h
    exact (Complex.nonneg_iff.mp h).1
  have hs : ∑ i, t i = (m:ℝ)*r := by
    have h := ha.isHermitian.trace_eq_sum_eigenvalues
    apply Complex.ofReal_injective
    simpa [Matrix.trace,hd,t,Complex.ofReal_sum] using h.symm
  have he : A.det.re = ∏ i, t i := by
    have h : A.det = ↑(∏ i, t i) := by
      rw [ha.isHermitian.det_eq_prod_eigenvalues,Complex.ofReal_prod]
      rfl
    rw [h,Complex.ofReal_re]
  let w := fun _ : Fin m => (m:ℝ)⁻¹
  have hn : (m:ℝ) ≠ 0 := by positivity
  have hw (i : Fin m) (_ : i ∈ univ) : 0 < w i := by unfold w;positivity
  have hu : ∑ i, w i = 1 := by simp [w,hn]
  have ht : ∑ i, w i*t i = r := by
    unfold w;rw [← mul_sum,hs,inv_mul_cancel_left₀ hn]
  have hp : 0 ≤ ∏ i, t i := prod_nonneg h0
  have hb := Real.geom_mean_le_arith_mean_weighted univ w t (fun i h => (hw i h).le) hu h0
  rw [ht,show (∏ i, t i ^ w i) = _ from Real.finsetProd_rpow univ t h0 ((m:ℝ)⁻¹)] at hb
  rw [he,Real.sqrt_inj hp (pow_nonneg hr _)]
  refine ⟨Real.sqrt_le_sqrt ?_,?_,?_⟩
  · simpa only [Real.rpow_inv_natCast_pow hp hm.ne'] using
      pow_le_pow_left₀ (Real.rpow_nonneg hp _) hb m
  · intro h
    have hg : ∏ i, t i ^ w i = ∑ i, w i*t i := by
      rw [ht,Real.finsetProd_rpow univ t h0,h,Real.pow_rpow_inv_natCast hr hm.ne']
    have ht' (i : Fin m) : t i = r :=
      ((Real.geom_mean_eq_arith_mean_weighted_iff_of_pos' univ w t hw hu h0).mp hg i
        (mem_univ _)).trans ht
    have hd' : diagonal (RCLike.ofReal ∘ ha.isHermitian.eigenvalues) =
        (r:ℂ) • (1:Matrix (Fin m) (Fin m) ℂ) := by
      ext i j
      by_cases h : i=j
      · subst j;simpa using congrArg Complex.ofReal (ht' i)
      · simp [h]
    have hh := ha.isHermitian.spectral_theorem
    rw [hd',Unitary.conjStarAlgAut_apply,Matrix.mul_smul,mul_one,Matrix.smul_mul,
      ← Unitary.coe_star,Unitary.coe_mul_star_self] at hh
    intro i j hij
    rw [hh];simp [hij]
  · intro h
    have hd' : A = diagonal (fun _ => (r:ℂ)) := by
      ext i j
      by_cases he : i=j
      · subst j;simp [hd]
      · simp [h i j he,he]
    rw [← he,hd',det_diagonal,prod_const,card_univ,Fintype.card_fin,← Complex.ofReal_pow,
      Complex.ofReal_re]

/-- Quality is the nonnegative square root of the Gram determinant. -/
@[expose] public def quality (P : Fin m → M) (l : ℕ) :=
  Real.sqrt (Matrix.of fun i j => ((centered (P i) l)ᴴ * centered (P j) l).trace).det.re

/-- Equation (2) and its equality criterion with m=n²−1. -/
public theorem volume_bound [NeZero n] (P : Fin m → M) (l : ℕ)
    (hm : 0<m) (hc : m=n^2-1) (hh : ∀ i, (P i).IsHermitian)
    (hp : ∀ i, P i*P i=P i) (hr : ∀ i, (P i).rank=l) :
    quality P l ≤ Real.sqrt (((l:ℝ)*(1-l/(n:ℝ)))^(n^2-1)) ∧
    (quality P l = Real.sqrt (((l:ℝ)*(1-l/(n:ℝ)))^(n^2-1)) ↔
      ∀ i j, i≠j → ((centered (P i) l)ᴴ * centered (P j) l).trace = 0) := by
  let A := Matrix.of fun i j => ((centered (P i) l)ᴴ * centered (P j) l).trace
  let R : Matrix (Fin n × Fin n) (Fin m) ℂ :=
    Matrix.of fun p i => centered (P i) l p.1 p.2
  have h : Rᴴ*R=A := by
    ext i j
    simp only [A,R,Matrix.of_apply,mul_apply,conjTranspose_apply,Matrix.trace,diag_apply,
      Fintype.sum_prod_type]
    rw [sum_comm]
  have ht (i : Fin m) : A i i = ↑((l:ℝ)*(1-l/(n:ℝ))) := by
    simp only [A,Matrix.of_apply,center_norm_sq _ _ (hh i) (hp i) (hr i)]
    push_cast;ring
  have ha : A.PosSemidef := h ▸ posSemidef_conjTranspose_mul_self R
  rw [← hc]
  exact optimal ha hm _ ht

/-- The information expression of (8), with m=n²−1 and a common additive constant. -/
@[expose] public def info (m : ℕ) (N Q : ℝ) := (m:ℝ)/2 * Real.log (N/2) + Real.log Q

/-- Equation (9) as an exact ratio under the fixed-information model. -/
public theorem repetitions (hm : 0<m) {N N' Q Q' : ℝ}
    (hN : 0<N) (hN' : 0<N') (hq : 0<Q) (hq' : 0<Q') :
    info m N Q = info m N' Q' ↔ N'/N = (Q'/Q)^((-2:ℝ)/(m:ℝ)) := by
  have hn : (m:ℝ) ≠ 0 := by positivity
  have hp : 0 < (Q'/Q)^((-2:ℝ)/(m:ℝ)) := by positivity
  have hi := Real.log_injOn_pos.eq_iff (show N'/N ∈ Set.Ioi (0:ℝ) from div_pos hN' hN) hp
  rw [← hi,Real.log_div hN'.ne' hN.ne',Real.log_rpow (div_pos hq' hq),
    Real.log_div hq'.ne' hq.ne']
  unfold info
  rw [Real.log_div hN.ne' (by norm_num),Real.log_div hN'.ne' (by norm_num)]
  field_simp
  constructor <;> intro h <;> linarith

/-- One extra repetition really does compensate the rounded value in
(6) even when compared to the exact upper bound (2). -/
public theorem extra_trial :
    info 35 100000 (Real.sqrt ((3/2:ℝ)^35)) ≤ info 35 100001 (120653/100) := by
  have h : (100000/2:ℝ)^35 * (3/2)^35 ≤ (100001/2:ℝ)^35 * (120653/100)^2 := by norm_num
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at hh
  unfold info
  rw [Real.log_sqrt (by positivity),Real.log_pow]
  norm_num at hh ⊢
  linarith

end
end QatlibQuantumMeasurement.Papers.ProjOptQST20
