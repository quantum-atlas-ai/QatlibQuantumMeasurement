module

public import QatlibQuantumMeasurement.Papers.ProjectiveIC21.ReflectionBasis
public import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.JointEigenspace
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Tactic.Module

/-!
# From a partition of a unitary basis to rank-one settings

Theorem 2, Appendix B. Split each unitary into two symmetric maps.
Using all nonzero joint eigenspaces handles degeneracies and repeated
eigenvalues without imposing a simple-spectrum condition.
-/

open Matrix Module LinearMap
open scoped InnerProductSpace

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21

variable {d : ℕ}

private abbrev E (d : ℕ) := EuclideanSpace ℂ (Fin (d+1))
private abbrev ONB (d : ℕ) := OrthonormalBasis (Fin (d+1)) ℂ (E d)

private theorem joint {κ : Type} [Fintype κ] (T : κ → Module.End ℂ (E d))
    (hs : ∀ i, (T i).IsSymmetric) (hc : ∀ i j, Commute (T i) (T j)) :
    ∃ (b : ONB d) (χ : Fin (d+1) → κ → ℂ), ∀ j i, T i (b j) = χ j i • b j := by
  classical
  let V (χ : κ → ℂ) := ⨅ i, (T i).eigenspace (χ i)
  let J := {χ // V χ ≠ ⊥}
  let F : J → ∀ i, (T i).Eigenvalues :=
    fun χ i => ⟨χ.val i, ne_bot_of_le_ne_bot χ.property (iInf_le _ i)⟩
  have hi : Function.Injective F := by
    intro x y he
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun he i))
  let : Finite J := Finite.of_injective F hi
  let : Fintype J := Fintype.ofFinite J
  have ho := (IsSymmetric.orthogonalFamily_iInf_eigenspaces hs).comp
    (Subtype.coe_injective : Function.Injective (Subtype.val : J → (κ → ℂ)))
  have hd : DirectSum.IsInternal (fun χ : J => V χ.val) := by
    apply ho.isInternal_iff.mpr
    rw [Submodule.orthogonal_eq_bot_iff,iSup_ne_bot_subtype]
    exact IsSymmetric.iSup_iInf_eq_top_of_commute hs (fun i j _ => hc i j)
  have hn : finrank ℂ (E d) = d+1 := by simp [E]
  refine ⟨hd.subordinateOrthonormalBasis hn ho,
    fun j => (hd.subordinateOrthonormalBasisIndex hn j ho).val,?_⟩
  intro j i
  have hj := hd.subordinateOrthonormalBasis_subordinate hn j ho
  exact Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hj i)

private theorem common (U : Fin d → Op d)
    (hu : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1)
    (hc : ∀ i j, Commute (U i) (U j)) :
    ∃ b : ONB d, ∀ i, ∃ c : Fin (d+1) → ℂ, ∀ j, U i *ᵥ (b j).ofLp = c j • (b j).ofLp := by
  let f (i : Fin d) : Module.End ℂ (E d) := (U i).toEuclideanLin
  have hf (i j) : Commute (f i) (f j) := by
    show f i * f j = f j * f i
    simpa only [f,Matrix.toEuclideanLin,Matrix.toLpLin_mul_same] using!
      congrArg Matrix.toEuclideanLin (hc i j).eq
  have hs (i j) : Commute (f i) (star (f j)) := by
    have he : U i * (U j)ᴴ = (U j)ᴴ * U i := by
      calc
        _ = ((U j)ᴴ * U j) * U i * (U j)ᴴ := by rw [(hu j).1,one_mul]
        _ = _ := by rw [mul_assoc _ (U j), (hc j i).eq, mul_assoc, mul_assoc, (hu j).2, mul_one]
    change (U i).toEuclideanLin * (U j).toEuclideanLin.adjoint =
      (U j).toEuclideanLin.adjoint * (U i).toEuclideanLin
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    simpa only [Matrix.toEuclideanLin,Matrix.toLpLin_mul_same] using!
      congrArg Matrix.toEuclideanLin he
  let T : Fin d × Bool → Module.End ℂ (E d) := fun p =>
    if p.2 then Complex.I • (f p.1 - star (f p.1)) else f p.1 + star (f p.1)
  have ht (p) : (T p).IsSymmetric := by
    rw [LinearMap.isSymmetric_iff_isSelfAdjoint]
    change star (T p) = T p
    rcases p with ⟨i,_|_⟩
    · simp [T,add_comm]
    · simp only [T,ite_true,star_smul,star_sub,star_star,Complex.star_def,Complex.conj_I]
      rw [neg_smul,← smul_neg,neg_sub]
  have hcomm (p q) : Commute (T p) (T q) := by
    obtain ⟨i,b⟩ := p
    obtain ⟨j,c⟩ := q
    have hss : Commute (star (f i)) (star (f j)) := by
      show star (f i) * star (f j) = star (f j) * star (f i)
      rw [← star_mul,← star_mul,(hf j i).eq]
    have ha := hs i j
    have hb := (hs j i).symm
    have he := hf i j
    cases b <;> cases c
    · exact (he.add_right ha).add_left (hb.add_right hss)
    · exact ((he.sub_right ha).add_left (hb.sub_right hss)).smul_right _
    · exact ((he.add_right ha).sub_left (hb.add_right hss)).smul_left _
    · exact (((he.sub_right ha).sub_left (hb.sub_right hss)).smul_left _).smul_right _
  obtain ⟨b,χ,hb⟩ := joint T ht hcomm
  refine ⟨b,fun i => ⟨fun j => (χ j (i,false)-Complex.I*χ j (i,true))/2,fun j => ?_⟩⟩
  have he : (2:ℂ) • f i = T (i,false) - Complex.I • T (i,true) := by
    simp only [T,ite_false,Bool.false_eq_true,ite_true,smul_smul,Complex.I_mul_I,neg_smul,one_smul]
    module
  have hv := DFunLike.congr_fun he (b j)
  simp only [LinearMap.smul_apply,LinearMap.sub_apply,hb,smul_smul,← sub_smul] at hv
  have hw := congrArg ((2:ℂ)⁻¹ • ·) hv
  simp only [smul_smul,inv_mul_cancel₀ (by norm_num : (2:ℂ) ≠ 0),one_smul,← div_eq_inv_mul] at hw
  exact congrArg WithLp.ofLp hw

private noncomputable def proj (b : ONB d) (i : Fin (d+1)) := vecMulVec (b i).ofLp (star (b i).ofLp)

private theorem sum_proj (b : ONB d) : ∑ i, proj b i = 1 := by
  apply Matrix.mulVec_injective
  funext x
  rw [Matrix.sum_mulVec,Matrix.one_mulVec]
  have ht := congrArg WithLp.ofLp (b.sum_repr (WithLp.toLp 2 x))
  rw [WithLp.ofLp_sum] at ht
  refine Eq.trans ?_ ht
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [proj,vecMulVec_mulVec,OrthonormalBasis.repr_apply_apply,
    EuclideanSpace.inner_eq_star_dotProduct,dotProduct_comm]
  ext j
  simp [mul_comm]

private theorem resolution (U : Fin d → Op d)
    (hu : ∀ i, (U i)ᴴ * U i = 1 ∧ U i * (U i)ᴴ = 1)
    (hc : ∀ i j, Commute (U i) (U j)) :
    ∃ (M : Setting d) (b : ONB d), M.val = proj b ∧
      ∀ i, ∃ c : Fin (d+1) → ℂ, U i = ∑ j, c j • M.val j := by
  obtain ⟨b,hb⟩ := common U hu hc
  have he (i j) : star (b i).ofLp ⬝ᵥ (b j).ofLp = if i=j then 1 else 0 := by
    rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct]
    exact orthonormal_iff_ite.mp b.orthonormal i j
  refine ⟨⟨proj b,?_,?_,?_,sum_proj b⟩,b,rfl,?_⟩
  · intro i; simp [proj,conjTranspose_vecMulVec]
  · intro i; simp [proj,vecMulVec_mul_vecMulVec,he]
  · intro i j h; simp [proj,vecMulVec_mul_vecMulVec,he,h]
  · intro i
    obtain ⟨c,hc⟩ := hb i
    refine ⟨c,?_⟩
    calc
      _ = U i * (∑ j, proj b j) := by rw [sum_proj,mul_one]
      _ = _ := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        change U i * proj b j = c j • proj b j
        rw [proj,Matrix.mul_vecMulVec,hc]
        ext
        simp [vecMulVec_apply,mul_assoc]

/-- Reverse direction of Theorem 2. Each setting consists precisely of
the rank-one projectors onto an orthonormal basis. -/
public theorem rank_one_settings (B : Option (Fin (d+2) × Fin d) → Op d)
    (hI : B none = 1) (hspan : Submodule.span ℂ (Set.range B) = ⊤)
    (hu : ∀ i, (B i)ᴴ * B i = 1 ∧ B i * (B i)ᴴ = 1)
    (hc : ∀ s i j, Commute (B (some (s,i))) (B (some (s,j)))) :
    ∃ M : Fin (d+2) → Setting d, measured M = ⊤ ∧
      ∀ s, ∃ b : OrthonormalBasis (Fin (d+1)) ℂ (EuclideanSpace ℂ (Fin (d+1))),
        ∀ j, (M s).val j = vecMulVec (b j).ofLp (star (b j).ofLp) := by
  choose M b hb he using fun s => resolution (fun i => B (some (s,i)))
    (fun i => hu _) (hc s)
  exact ⟨M,spectral_sufficient M B hI hspan he,fun s => ⟨b s,fun j => congrFun (hb s) j⟩⟩

end QatlibQuantumMeasurement.Papers.ProjectiveIC21
