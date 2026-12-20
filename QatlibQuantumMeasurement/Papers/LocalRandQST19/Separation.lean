module

public import QatlibQuantumMeasurement.Papers.LocalRandQST19.LocalRandomInversion
public import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.LinearCombination

/-! ## A nonsingular record exists

A permutation of the eigenvalues of one nonzero traceless Hermitian
matrix has a nonzero pairing with the eigenvalues of the other. This
shows that the observable orbit separates the entire traceless space.
-/

open Matrix Complex
open scoped Matrix.Norms.L2Operator
namespace QatlibQuantumMeasurement.Papers.LocalRandQST19
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "C" => Unitary.conjStarAlgAut ℂ M

private theorem permuted {x y : Fin d → ℂ} {i j a b : Fin d}
    (hx : x i ≠ x j) (hy : y a ≠ y b)
    (hz : ∀ σ : Equiv.Perm (Fin d), (∑ k, x (σ k)*y k) = 0) : False := by
  have hij : i ≠ j := fun h => hx (congrArg x h)
  have hab : a ≠ b := fun h => hy (congrArg y h)
  let τ := Equiv.swap a i
  have he : τ a = i := Equiv.swap_apply_left _ _
  let σ := τ.trans (Equiv.swap (τ b) j)
  have h₁ : σ a = i := by
    have hn : i ≠ τ b := fun h => hab (τ.injective (he.trans h))
    rw [show σ = _ from rfl,Equiv.trans_apply,he,Equiv.swap_apply_of_ne_of_ne hn hij]
  have h₂ : σ b = j := Equiv.swap_apply_left _ _
  let π := (Equiv.swap a b).trans σ
  have h : (∑ k ∈ ({a,b} : Finset (Fin d)), (x (σ k)*y k - x (π k)*y k)) = 0 := by
    rw [Finset.sum_subset (Finset.subset_univ _),Finset.sum_sub_distrib,hz,hz,sub_self]
    intro k _ hk
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or] at hk
    simp [π,Equiv.swap_apply_of_ne_of_ne hk.1 hk.2]
  simp [hab,π,h₁,h₂] at h
  apply mul_ne_zero (sub_ne_zero.mpr hx) (sub_ne_zero.mpr hy)
  linear_combination h

private theorem spectrum [NeZero d] (A : M) (ha : A.IsHermitian) (ht : A.trace = 0)
    (hn : A ≠ 0) :
    ∃ (v : G) (x : Fin d → ℂ), A = C v (diagonal x) ∧ ∃ i j, x i ≠ x j := by
  let v : G := ha.eigenvectorUnitary
  let x := RCLike.ofReal (K := ℂ) ∘ ha.eigenvalues
  have he : A = C v (diagonal x) := ha.spectral_theorem
  refine ⟨v,x,he,?_⟩
  by_contra! h
  have e : diagonal x = x 0 • (1 : M) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [h i 0]
    simp [hij]
  rw [e,map_smul,map_one] at he
  rw [he,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at ht
  have h0 := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast NeZero.ne d)
  exact hn (by rw [he,h0,zero_smul])

private theorem orthogonal [NeZero d] (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) (A : M) (ha : A.IsHermitian) (htr : A.trace = 0)
    (hz : ∀ u : G, (C u O * A).trace = 0) : A = 0 := by
  by_contra hA
  obtain ⟨v,x,hv,i,j,hx⟩ := spectrum O ho ht hn
  obtain ⟨w,y,hw,a,b,hy⟩ := spectrum A ha htr hA
  refine permuted hx hy fun σ => ?_
  let p : G := ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose,conjTranspose_permMatrix,← permMatrix_mul,inv_mul_cancel,
      permMatrix_one])⟩
  have hp (k) : C p (diagonal x) k k = x (σ k) := by
    rw [Unitary.conjStarAlgAut_apply,show (p : M) = σ.permMatrix ℂ from rfl,star_eq_conjTranspose]
    simp only [conjTranspose_permMatrix,Equiv.Perm.permMatrix,PEquiv.toMatrix_toPEquiv_mul,
      PEquiv.mul_toMatrix_toPEquiv,submatrix_apply,id_eq,Equiv.Perm.inv_def,Equiv.symm_symm,
      diagonal_apply_eq]
  have he := hz (w * (p * star v))
  rw [hv,hw,Unitary.conjStarAlgAut_mul_apply,Unitary.conjStarAlgAut_mul_apply,
    ← Unitary.conjStarAlgAut_symm,StarAlgEquiv.symm_apply_apply,← map_mul,
    Unitary.conjStarAlgAut_apply,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul] at he
  simpa only [Matrix.trace,diag_apply,Matrix.mul_diagonal,hp] using he

private theorem orthogonal_complex [NeZero d] (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) (A : M) (htr : A.trace = 0) (hz : ∀ u : G, (C u O * A).trace = 0) :
    A = 0 := by
  have hs (u : G) : (C u O * Aᴴ).trace = 0 := by
    have hh : (C u O)ᴴ = C u O := by
      rw [← star_eq_conjTranspose,← map_star,star_eq_conjTranspose,ho.eq]
    rw [trace_mul_comm,← hh,← conjTranspose_mul,trace_conjTranspose,hz,star_zero]
  have hr := orthogonal O ho ht hn (A + Aᴴ) (isHermitian_add_transpose_self _)
    (by simp [htr]) (fun u => by rw [Matrix.mul_add,trace_add,hz,hs,add_zero])
  have hi := orthogonal O ho ht hn (I • (A-Aᴴ)) (by
    unfold Matrix.IsHermitian
    rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,star_def,conj_I,
      neg_smul, ← smul_neg, neg_sub]) (by simp [htr]) (fun u => by rw [Matrix.mul_smul,trace_smul,Matrix.mul_sub,trace_sub,hz,hs,sub_self,smul_zero])
  have he := sub_eq_zero.mp ((smul_eq_zero.mp hi).resolve_left I_ne_zero)
  rw [← he,← two_smul ℂ] at hr
  exact (smul_eq_zero.mp hr).resolve_left two_ne_zero


variable [NeZero d] {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def dataRow (O : M) (B : ι → M) (u : G) (j : ι) :=
  ((u : M)ᴴ * O * u * B j).trace

private theorem row_span (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) (B : ι → M) (hb : ∀ i, (B i).trace = 0)
    (hg : ∀ i j, (B i * B j).trace = if i = j then 1 else 0) :
    Submodule.span ℂ (Set.range (dataRow O B)) = ⊤ := by
  apply Submodule.eq_top_iff'.mpr
  intro z
  by_contra h
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem h
  let c (i : ι) := f (Pi.single i 1)
  let A := ∑ i, c i • B i
  have he (x : ι → ℂ) : f x = ∑ i, c i * x i := by
    have eq : ∑ i, (x i) • (Pi.single i 1 : ι → ℂ) = x := by
      ext i
      simp [Finset.sum_apply,Pi.single_apply]
    conv_lhs => rw [← eq]
    simp [c,mul_comm]
  have hA : A = 0 := by
    refine orthogonal_complex O ho ht hn A (by simp [A,trace_sum,hb]) ?_
    intro u
    have h0 : f (dataRow O B (star u)) = 0 :=
      LinearMap.mem_ker.mp (hker (Submodule.subset_span ⟨_,rfl⟩))
    rw [he] at h0
    simpa [A,dataRow,Matrix.mul_sum,trace_sum,← star_eq_conjTranspose] using h0
  have hc (i) : c i = 0 := by
    have he' : (A * B i).trace = 0 := by rw [hA,zero_mul,trace_zero]
    simpa [A,Finset.sum_mul,trace_sum,hg] using he'
  exact hf (by simp [he,hc])

/-- A square full-rank design exists for the fixed observable and the
orthonormal traceless coordinates of (3). -/
public theorem nonsingular_record (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) (B : ι → M) (hb : ∀ i, (B i).trace = 0)
    (hg : ∀ i j, (B i * B j).trace = if i = j then 1 else 0) :
    ∃ v : ι → G, (observabilityMatrix (fun i => v i) O B).det ≠ 0 := by
  obtain ⟨κ,s,_,hs,hi⟩ := exists_linearIndependent' ℂ (dataRow O B)
  have : Finite κ := hi.finite
  let _ := Fintype.ofFinite κ
  have hk : Fintype.card ι = Fintype.card κ := by
    rw [← finrank_span_eq_card hi,hs,row_span O ho ht hn B hb hg,finrank_top]
    simp
  let e : ι ≃ κ := Fintype.equivOfCardEq hk
  refine ⟨s ∘ e,?_⟩
  rw [← isUnit_iff_ne_zero,← Matrix.isUnit_iff_isUnit_det,← Matrix.linearIndependent_row_iff_isUnit]
  exact hi.comp _ e.injective

end QatlibQuantumMeasurement.Papers.LocalRandQST19
