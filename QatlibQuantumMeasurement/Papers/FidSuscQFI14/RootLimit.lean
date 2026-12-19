module

public import QatlibQuantumMeasurement.Papers.FidSuscQFI14.SpectralSLD
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
import Mathlib.Topology.Instances.Matrix
import Mathlib.Tactic.NoncommRing

/-!
# Compressed square-root limits for Eqs. (4)–(21)

Let P be the diagonal base state, S its positive square root and
R the positive square root of SρS. In each positive row i we can
right-divide the equation for R²−P² by R+pᵢI. On a zero row the
sandwich vanishes identically. This avoids differentiating the
square-root function on the entire positive cone at a singular point.
-/

open Matrix Complex Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

@[expose] public def base (p : ι → ℝ) : M := diagonal (fun i => (p i:ℂ))
@[expose] public def root (p : ι → ℝ) : M := diagonal (fun i => (Real.sqrt (p i):ℂ))
@[expose] public def compressed (p : ι → ℝ) (A : M) := CFC.sqrt (root p * A * root p)

variable {p : ι → ℝ}

omit [Fintype ι] in
private lemma bp (h : ∀ i, 0 ≤ p i) : (base p).PosSemidef :=
  PosSemidef.diagonal fun i => (RCLike.ofReal_nonneg (K:=ℂ)).mpr (h i)

omit [Fintype ι] in
private lemma rp (p : ι → ℝ) : (root p).PosSemidef :=
  PosSemidef.diagonal fun _ => (RCLike.ofReal_nonneg (K:=ℂ)).mpr (Real.sqrt_nonneg _)

/-- The compressed matrix uses the actual positive square root. -/
public theorem sqrt_base (h : ∀ i, 0 ≤ p i) : CFC.sqrt (base p) = root p := by
  apply CFC.sqrt_unique
  · unfold root base
    rw [diagonal_mul_diagonal]
    congr 1
    funext i
    exact_mod_cast Real.mul_self_sqrt (h i)
  · exact (rp p).nonneg

private lemma sq_base (h : ∀ i, 0 ≤ p i) : root p * base p * root p = (base p)^2 := by
  have he : root p * root p = base p := by
    rw [← sqrt_base h,CFC.sqrt_mul_sqrt_self _ (bp h).nonneg]
  calc
    _ = root p * (root p * root p) * root p := by rw [he]
    _ = (root p * root p)^2 := by noncomm_ring
    _ = _ := by rw [he]

private lemma ps {A : M} (p : ι → ℝ) (ha : A.PosSemidef) : 0 ≤ root p * A * root p := by
  simpa only [(rp p).isHermitian.eq] using (ha.mul_mul_conjTranspose_same (root p)).nonneg

private lemma sq_comp {A : M} (p : ι → ℝ) (ha : A.PosSemidef) :
    compressed p A * compressed p A = root p * A * root p :=
  CFC.sqrt_mul_sqrt_self _ (ps p ha)

private lemma comp_pos (p : ι → ℝ) (A : M) : (compressed p A).PosSemidef :=
  nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)

private lemma cont {ρ : ℝ → M} (h : ∀ i, 0 ≤ p i) (hr : ∀ t, (ρ t).PosSemidef)
    (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p))) :
    Tendsto (fun t => compressed p (ρ t)) (𝓝[≠] 0) (𝓝 (base p)) := by
  have ht := (hc.const_mul (root p)).mul_const (root p)
  have he := (CFC.continuousOn_sqrt _ (ps p (bp h))).tendsto.comp
    (tendsto_nhdsWithin_iff.mpr ⟨ht,Eventually.of_forall (fun t => ps p (hr t))⟩)
  rw [sq_base h,CFC.sqrt_sq _ (bp h).nonneg] at he
  exact he

private lemma right_inverse {X : M} (hx : X.PosSemidef) {s : ℝ} (hs : 0 < s) :
    IsUnit (X + (s:ℂ) • (1:M)).det := by
  rw [← Matrix.isUnit_iff_isUnit_det]
  have hh : 0 < (s:ℂ) := by simpa [Complex.pos_iff] using hs
  exact (PosDef.posSemidef_add hx (PosDef.one.smul hh)).isUnit

private lemma right_mul (P X : M) (i : ι) (s : ℝ)
    (hd : ∀ j, P i j = if i=j then (s:ℂ) else 0)
    (hu : IsUnit (X + (s:ℂ) • (1:M)).det) (j : ι) :
    (X-P) i j = ((X*X-P*P)*(X+(s:ℂ) • (1:M))⁻¹) i j := by
  let D := X+(s:ℂ) • (1:M)
  have he (l : ι) : ((X-P)*D) i l = (X*X-P*P) i l := by
    unfold D
    rw [mul_add,mul_smul_comm,mul_one,sub_mul,Matrix.add_apply,Matrix.smul_apply,
      Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,smul_eq_mul]
    have hm (Y : M) : (P*Y) i l = (s:ℂ)*Y i l := by simp [mul_apply,hd,ite_mul]
    rw [hm,hm]
    ring
  have hy : ((X-P)*D*D⁻¹) i j = ((X*X-P*P)*D⁻¹) i j := by
    rw [mul_apply,mul_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [he]
  rw [Matrix.mul_assoc,Matrix.mul_nonsing_inv D hu,mul_one] at hy
  exact hy

/-- First derivative of the positive compressed square root, on
every positive row, stated as a difference quotient. -/
public theorem root_entry {ρ : ℝ → M} {A : M} (h : ∀ i, 0 ≤ p i)
    (hr : ∀ t, (ρ t).PosSemidef) (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)))
    (ha : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 A))
    (i j : ι) (hi : 0 < p i) :
    Tendsto (fun t => (compressed p (ρ t)-base p) i j / (t:ℂ)) (𝓝[≠] 0)
      (𝓝 (((Real.sqrt (p i):ℂ)*A i j*(Real.sqrt (p j):ℂ))/((p i+p j:ℝ):ℂ))) := by
  let D := fun X : M => X + (p i:ℂ) • (1:M)
  have hu : IsUnit (D (base p)).det := right_inverse (bp h) hi
  have hinv : ContinuousAt (Inv.inv : M → M) (D (base p)) := by
    apply continuousAt_matrix_inv
    rw [Ring.inverse_eq_inv']
    exact continuousAt_inv₀ hu.ne_zero
  have hv := hinv.tendsto.comp ((cont h hr hc).add_const ((p i:ℂ) • (1:M)))
  let B := root p * A * root p * (D (base p))⁻¹
  have hb : B * D (base p) = root p*A*root p := by
    unfold B
    rw [Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one]
  have he : B i j = (Real.sqrt (p i):ℂ)*A i j*(Real.sqrt (p j):ℂ)/((p i+p j:ℝ):ℂ) := by
    rw [eq_div_iff (ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg hi (h j)).ne')]
    have he := congrArg (fun Z : M => Z i j) hb
    simp [D,base,root,mul_add,diagonal_mul,mul_diagonal] at he
    push_cast
    linear_combination he
  rw [← he]
  have ht := ((ha.const_mul (root p)).mul_const (root p)).mul hv
  have heval : Continuous (fun X : M => X i j) := continuous_apply_apply i j
  apply ((heval.tendsto B).comp ht).congr'
  refine Eventually.of_forall fun t => ?_
  change (root p * ((t:ℂ)⁻¹ • (ρ t-base p)) * root p * (D (compressed p (ρ t)))⁻¹) i j =
    (compressed p (ρ t)-base p) i j / (t:ℂ)
  rw [right_mul _ _ i (p i) (fun j => by simp [base,diagonal_apply]) (right_inverse (comp_pos _ _) hi),
    sq_comp p (hr t),← sq,← sq_base h,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,
    Matrix.smul_apply,smul_eq_mul,div_eq_inv_mul,mul_sub,sub_mul]


omit [DecidableEq ι] in
private lemma row_square {X : M} (h : X.IsHermitian) (i : ι) :
    (X*X) i i = ∑ j, (normSq (X i j):ℂ) := by
  rw [mul_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← h.apply j i,star_def,mul_conj]

private lemma vanished {Y : M} (hy : Y.PosSemidef) {i : ι} (hi : p i = 0) :
    compressed p Y i i = 0 := by
  have hh := row_square (comp_pos p Y).isHermitian i
  rw [sq_comp p hy] at hh
  have hs : ∑ j, normSq (compressed p Y i j) = 0 := by
    have he := congrArg Complex.re hh.symm
    simpa [root,mul_diagonal,diagonal_mul,hi,re_sum] using he
  exact normSq_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => normSq_nonneg (compressed p Y i j))).mp hs i (Finset.mem_univ i))

private lemma row_loss (h : ∀ i, 0 ≤ p i) {Y : M} (hy : Y.PosSemidef)
    (i : ι) (hi : 0 < p i) (t : ℝ) :
    ((Y i i).re + p i - 2*(compressed p Y i i).re)/t^2 =
      ∑ j, normSq ((compressed p Y - base p) i j / (t:ℂ)) / p i := by
  let X := compressed p Y
  have he := row_square ((comp_pos p Y).isHermitian.sub (bp h).isHermitian) i
  rw [sub_mul,mul_sub,mul_sub,sq_comp p hy] at he
  have hd : (root p*Y*root p) i i = (p i:ℂ)*Y i i := by
    rw [root,mul_diagonal,diagonal_mul,mul_right_comm,← ofReal_mul,Real.mul_self_sqrt (h i)]
  rw [Matrix.sub_apply,Matrix.sub_apply,Matrix.sub_apply,hd] at he
  have hr : ∑ j, normSq ((X-base p) i j) = p i*((Y i i).re + p i - 2*(X i i).re) := by
    have ht := congrArg Complex.re he.symm
    simp only [base,mul_diagonal,diagonal_mul,diagonal_apply_eq,
      re_sum,ofReal_re,sub_re,mul_re,ofReal_im,mul_zero,sub_zero] at ht
    unfold X base
    rw [ht]
    ring
  simp only [normSq_div,normSq_ofReal,← Finset.sum_div]
  rw [hr]
  rw [div_right_comm,mul_div_cancel_left₀ _ hi.ne',sq]

omit [Fintype ι] [DecidableEq ι] in
private lemma weighted (h : ∀ i, 0 ≤ p i) (i j : ι) (hi : 0 < p i) (A : M) :
    normSq ((Real.sqrt (p i):ℂ) * A i j * (Real.sqrt (p j):ℂ) /
      ((p i+p j:ℝ):ℂ)) / p i = p j * normSq (A i j) / (p i + p j)^2 := by
  simp only [normSq_div,map_mul,normSq_ofReal,Real.mul_self_sqrt (h i),
    Real.mul_self_sqrt (h j)]
  field_simp

/-- The second-order trace loss. The hypothesis at zero populations
is the limit of their total diagonal weight in the original basis,
including the part caused by motion of the eigenvectors. -/
public theorem trace_limit {ρ : ℝ → M} {A : M} (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hr : ∀ t, (ρ t).PosSemidef) (ht : ∀ t, (ρ t).trace = 1)
    (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)))
    (ha : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 A))
    (c : ι → ℝ) (hk : ∀ i, p i = 0 →
      Tendsto (fun t : ℝ => (ρ t i i).re / t^2) (𝓝[≠] 0) (𝓝 (c i))) :
    Tendsto (fun t => 2*(1-(compressed p (ρ t)).trace.re)/t^2) (𝓝[≠] 0)
      (𝓝 (∑ i, if p i=0 then c i else ∑ j, p j*normSq (A i j)/(p i+p j)^2)) := by
  let f := fun (i : ι) t => ((ρ t i i).re + p i - 2*(compressed p (ρ t) i i).re)/t^2
  have he (t : ℝ) : 2*(1-(compressed p (ρ t)).trace.re)/t^2 = ∑ i, f i t := by
    have hh := congrArg Complex.re (ht t)
    simp only [trace,diag_apply,re_sum,one_re] at hh
    unfold f
    rw [← Finset.sum_div,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,hp,hh]
    rw [trace,re_sum]
    simp only [diag_apply]
    ring
  simp_rw [he]
  apply tendsto_finsetSum
  intro i _
  split
  · rename_i hi
    exact (hk i hi).congr' (Eventually.of_forall fun t => by
      simp [f,hi,vanished (hr t) hi])
  · rename_i hi
    have hp' := (h i).lt_of_ne (Ne.symm hi)
    simp only [f,row_loss h (hr _) i hp']
    apply tendsto_finsetSum
    intro j _
    rw [← weighted h i j hp' A]
    have hh := root_entry h hr hc ha i j hp'
    exact (Complex.continuous_normSq.continuousAt.tendsto.comp hh).div_const (p i)

end
end QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
