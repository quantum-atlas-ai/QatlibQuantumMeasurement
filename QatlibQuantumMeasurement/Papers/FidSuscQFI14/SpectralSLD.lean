module

public import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.BigOperators.Field
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Spectral frame calculation for Eqs. (31)–(41)

All indices include the kernel. The two input tangents are written
in the same eigenbasis. Only entries for which both eigenvalues vanish
are free in the defining SLD equation.
-/

namespace QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
open Matrix Complex
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

def metric (p : ι → ℝ) (L K : M) :=
  (diagonal (fun i => (p i:ℂ)) * (L*K+K*L)).trace.re / 2

def solves (p : ι → ℝ) (A L : M) : Prop :=
  L.IsHermitian ∧ A = (1/2:ℂ) •
    (diagonal (fun i => (p i:ℂ))*L + L*diagonal (fun i => (p i:ℂ)))

def fisher (p : ι → ℝ) (A B : M) :=
  ∑ i, ∑ j, 2*(A i j * star (B i j)).re / (p i+p j)

/-- Entrywise form of the actual SLD equation, including zero modes. -/
theorem entries {p : ι → ℝ} {A L : M} :
    solves p A L ↔ L.IsHermitian ∧
      ∀ i j, ((p i+p j:ℝ):ℂ)*L i j = 2*A i j := by
  unfold solves
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h i j
    rw [h]
    simp [diagonal_mul,mul_diagonal]
    ring
  · intro h
    ext i j
    simp [diagonal_mul,mul_diagonal]
    have hh := h i j
    push_cast at hh
    linear_combination -hh/2

/-- A minimum-support solution when the tangent vanishes on the
kernel–kernel block. -/
theorem canonical {p : ι → ℝ} {A : M} (ha : A.IsHermitian)
    (hk : ∀ i j, p i+p j=0 → A i j=0) :
    solves p A (Matrix.of fun i j => 2*A i j / ((p i+p j:ℝ):ℂ)) := by
  rw [entries]
  constructor
  · ext i j
    simp only [conjTranspose_apply,of_apply,star_div₀,star_mul,ha.apply]
    simp [add_comm (p j),mul_comm]
  · intro i j
    rw [of_apply]
    by_cases h : p i+p j=0
    · rw [h,hk i j h];simp
    exact mul_div_cancel₀ _ (ofReal_ne_zero.mpr h)

omit [Fintype ι] [DecidableEq ι] in
private theorem swap_term {L K : M} (hl : L.IsHermitian) (hk : K.IsHermitian) (i j : ι) :
    (L j i * star (K j i)).re = (L i j * star (K i j)).re := by
  rw [hk.apply,← hl.apply j i]
  simp [mul_re]

private lemma trace_form (p : ι → ℝ) (L K : M)
    (hl : L.IsHermitian) (hk : K.IsHermitian) :
    metric p L K = ∑ i, ∑ j, p i * (L i j * star (K i j)).re := by
  unfold metric
  simp only [trace,diag_apply,re_sum,Finset.sum_div]

  refine Finset.sum_congr rfl fun i _ => ?_
  rw [diagonal_mul,Matrix.add_apply,mul_apply,mul_apply,← Finset.sum_add_distrib,Finset.mul_sum,re_sum,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hk.apply j i,← hl.apply j i]
  simp [mul_re,mul_im]
  ring

omit [DecidableEq ι] in
private lemma symmetrize (p : ι → ℝ) (f : ι → ι → ℝ) (h : ∀ i j, f j i = f i j) :
    (∑ i, ∑ j, (p i+p j)*f i j) = 2*(∑ i, ∑ j, p i*f i j) := by
  simp only [add_mul,Finset.sum_add_distrib]
  have he : (∑ i, ∑ j, p j*f i j) = (∑ i, ∑ j, p i*f i j) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [h i j]
  rw [he,two_mul]

/-- Matrix trace definition (31) equals the spectral formula, with
zero summands on the free block. -/
theorem trace_eq {p : ι → ℝ} {A B L K : M} (ha : solves p A L) (hb : solves p B K) :
    metric p L K = fisher p A B := by
  rw [trace_form _ _ _ ha.1 hb.1]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← symmetrize p (fun i j => (L i j * star (K i j)).re) (swap_term ha.1 hb.1)]
  unfold fisher
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : p i+p j=0
  · simp [h]
  have hh : (p i+p j)^2 * (L i j * star (K i j)).re = 4*(A i j * star (B i j)).re := by
    have he := congrArg Complex.re
      (congrArg₂ (· * ·) ((entries.mp ha).2 i j) (congrArg star ((entries.mp hb).2 i j)))
    simp [mul_re,mul_im] at he ⊢
    linear_combination he
  field_simp
  nlinarith


/-- Spectral coordinates Uᵢⱼ = ⟨ψᵢ|∂ψⱼ⟩. -/
def tangent (p dp : ι → ℝ) (U : M) : M := Matrix.of fun i j =>
  if i=j then (dp i:ℂ) else ((p j-p i:ℝ):ℂ)*U i j

def splitInfo (p a b : ι → ℝ) (U V : M) :=
  (∑ i, a i*b i / p i) +
  (∑ i, ∑ j, 4*p i*(U i j * star (V i j)).re) -
  (∑ i, ∑ j, 8*p i*p j/(p i+p j)*(U i j * star (V i j)).re)

omit [Fintype ι] in
private lemma entry_split (p a b : ι → ℝ) (U V : M) (hp : ∀ i, 0 ≤ p i)
    (i j : ι) :
    2*(tangent p a U i j * star (tangent p b V i j)).re / (p i+p j) =
    (if i=j then a i*b i/p i else 0) +
    2*((p i+p j)*(U i j*star (V i j)).re) -
    8*p i*p j/(p i+p j)*(U i j*star (V i j)).re := by
  by_cases h : i = j
  · subst j
    by_cases hz : p i = 0
    · simp [tangent,hz]
    simp [tangent,mul_re]
    rw [← two_mul]
    field_simp
    ring
  by_cases hz : p i+p j = 0
  · have hi : p i = 0 := by linarith [hp i,hp j]
    have hj : p j = 0 := by linarith [hp i,hp j]
    simp [tangent,h,hi,hj]
  simp only [tangent,of_apply,ite_eq_right h,star_mul,star_def,conj_ofReal]
  rw [show ∀ x y z : ℂ, x*y*(z*x) = x^2*(y*z) by intros;ring,← ofReal_pow,re_ofReal_mul]
  field_simp
  ring

/-- Eqs. (37)–(39) for arbitrary finite rank, including couplings
between positive and zero eigenspaces. The real part corresponds
to symmetric logarithmic derivative information. -/
theorem decomposition (p a b : ι → ℝ) (U V : M) (hp : ∀ i, 0 ≤ p i)
    (hu : ∀ i j, U j i = -star (U i j)) (hv : ∀ i j, V j i = -star (V i j)) :
    fisher p (tangent p a U) (tangent p b V) = splitInfo p a b U V := by
  let f := fun i j => (U i j * star (V i j)).re
  have hf : ∀ i j, f j i = f i j := by
    intro i j
    unfold f
    rw [hu i j,hv i j]
    simp [mul_re]
  have hs := symmetrize p f hf
  unfold fisher
  simp_rw [entry_split p a b U V hp]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_ite_eq,Finset.mem_univ,
    ite_true,← Finset.mul_sum]
  unfold splitInfo
  simp only [mul_assoc,← Finset.mul_sum]
  unfold f at hs
  simp only [← Finset.mul_sum] at hs
  linarith

omit [DecidableEq ι] in
/-- The coincident-parameter specialization (40). -/
theorem diagonal_term (p a : ι → ℝ) (U : M) :
    splitInfo p a a U U =
      (∑ i, (a i)^2/p i) + (∑ i, ∑ j, 4*p i*‖U i j‖^2) -
      (∑ i, ∑ j, 8*p i*p j/(p i+p j)*‖U i j‖^2) := by
  simp [splitInfo,mul_conj,normSq_eq_norm_sq,sq]

/-- The rank-one specialization (41). -/
theorem pure_term (k : ι) (U V : M) :
    splitInfo (fun i => if i=k then 1 else 0) 0 0 U V =
      4*((∑ j, (U k j * star (V k j)).re) - (U k k * star (V k k)).re) := by
  let f := fun i j => (U i j * star (V i j)).re
  have h1 (i : ι) : (∑ j, 4*(if i=k then (1:ℝ) else 0)*f i j) =
      if i=k then 4*(∑ j, f k j) else 0 := by
    by_cases he : i=k <;> simp [he,Finset.mul_sum]
  have h2 (i : ι) : (∑ j, 8*(if i=k then (1:ℝ) else 0)*(if j=k then 1 else 0)/
      ((if i=k then 1 else 0)+(if j=k then 1 else 0))*f i j) =
      if i=k then 4*f k k else 0 := by
    by_cases he : i=k
    · subst i
      rw [Finset.sum_eq_single k]
      · norm_num
      · intro j _ h; simp [h]
      · simp
    simp [he]
  unfold splitInfo
  simp only [← show ∀ i j, f i j = (U i j * star (V i j)).re from fun _ _ => rfl,h1,h2]
  simp
  ring

end
end QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
