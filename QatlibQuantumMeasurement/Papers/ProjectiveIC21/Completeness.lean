module

public import QatlibQuantumMeasurement.Papers.SeqTomog20.PhysicalPair
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Injectivity, rank and extraction of independent effects

Theorem 1 of arXiv:2112.13052v1. The separation argument in Appendix A
uses that the effects sum to the identity. We use the physical decomposition
of a traceless Hermitian operator from the sequential measurement result.
-/

open Matrix Submodule Module
open scoped ComplexOrder MatrixOrder
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21

variable {n : ℕ} {ι : Type*}

/-- Equality of all Born probabilities determines a density operator. -/
@[expose] public def Determines (M : ι → Operator n) : Prop :=
  ∀ X Y, IsDensityOperator X → IsDensityOperator Y →
    (∀ i, (M i * X).trace = (M i * Y).trace) → X = Y

/-- Row i lists the matrix entries of effect i. -/
@[expose] public def flattened (M : ι → Operator n) : Matrix ι (Fin n × Fin n) ℂ :=
  Matrix.of fun i a => M i a.1 a.2

/-- In the trace pairing an annihilator can be taken Hermitian,
since the effects are Hermitian. -/
private lemma invisible (M : ι → Operator n) (hp : ∀ i, (M i).IsHermitian)
    (h : span ℂ (Set.range M) ≠ ⊤) :
    ∃ A : Operator n, A.IsHermitian ∧ A ≠ 0 ∧ ∀ i, (M i * A).trace = 0 := by
  obtain ⟨X,hX⟩ := not_forall.mp (mt Submodule.eq_top_iff'.mpr h)
  obtain ⟨f,hf,hker⟩ := Submodule.exists_le_ker_of_notMem hX
  let L : Operator n →ₗ[ℂ] Dual ℂ (Operator n) :=
    { toFun := fun A =>
        { toFun := fun Y => (Y*A).trace
          map_add' := by intros; simp [add_mul]
          map_smul' := by intros; simp }
      map_add' := by intros; ext; simp [mul_add]
      map_smul' := by intros; ext; simp }
  have hL : Function.Injective L := fun _ _ he =>
    Matrix.ext_iff_trace_mul_left.mpr (fun Y => DFunLike.congr_fun he Y)
  obtain ⟨A,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f:=L) (by rw [Subspace.dual_finrank_eq])).mp hL f
  have ha : A ≠ 0 := by intro he; exact hf (by rw [he,map_zero];rfl)
  have h0 (i) : (M i * A).trace = 0 :=
    LinearMap.mem_ker.mp (hker (subset_span ⟨i,rfl⟩))
  have h1 (i) : (M i * Aᴴ).trace = 0 := by
    rw [trace_mul_comm,← (hp i).eq,← conjTranspose_mul,trace_conjTranspose,h0,star_zero]
  by_cases hz : A+Aᴴ = 0
  · have hn : A-Aᴴ ≠ 0 := by
      intro he
      exact ha ((smul_eq_zero.mp (show (2:ℂ) • A = 0 by
        rw [two_smul];simpa only [← sub_eq_zero.mp he] using hz)).resolve_left (by norm_num))
    refine ⟨Complex.I • (A-Aᴴ),?_,smul_ne_zero Complex.I_ne_zero hn,?_⟩
    · unfold Matrix.IsHermitian
      rw [conjTranspose_smul,conjTranspose_sub,conjTranspose_conjTranspose,
        Complex.star_def,Complex.conj_I,neg_smul,← smul_neg,neg_sub]
    · intro i; simp [mul_sub,h0,h1]
  · exact ⟨A+Aᴴ,Matrix.isHermitian_add_transpose_self A,hz,fun i => by simp [mul_add,h0,h1]⟩

variable [Fintype ι]

/-- For a complete POVM, injectivity on physical states already gives
injectivity on all matrices. -/
public theorem determines_iff_span (M : ι → Operator n) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) :
    Determines M ↔ span ℂ (Set.range M) = ⊤ := by
  constructor
  · intro h
    by_contra hn
    obtain ⟨A,hA,ha,h0⟩ := invisible M (fun i => (hp i).isHermitian) hn
    have ht : A.trace = 0 := by
      calc
        _ = ((∑ i, M i)*A).trace := by rw [hs,one_mul]
        _ = 0 := by simp [Finset.sum_mul,trace_sum,h0]
    obtain ⟨X,Y,t,hX,hY,ht,hxy⟩ := SeqTomog20.trace_zero_density_difference A hA ht ha
    have he : X = Y := by
      apply h X Y hX hY
      intro i
      have he := h0 i
      rw [hxy,Matrix.mul_smul,trace_smul,smul_eq_mul,mul_sub,trace_sub] at he
      exact sub_eq_zero.mp ((mul_eq_zero.mp he).resolve_left (by exact_mod_cast ht.ne'))
    exact ha (by simp [hxy,he])
  · intro h X Y _ _ he
    apply Matrix.ext_iff_trace_mul_left.mpr
    intro Z
    obtain ⟨c,rfl⟩ := (mem_span_range_iff_exists_fun ℂ (v:=M) (x:=Z)).mp (by rw [h];trivial)
    simp [Finset.sum_mul,trace_sum,he]

/-- Both of the algebraic tests in Theorem 1, including a selection of
actual outcome labels with the asserted cardinality. -/
public theorem rank_criterion (M : ι → Operator n) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) :
    (Determines M ↔ (flattened M).rank = n^2) ∧
    (Determines M ↔ ∃ s : Fin (n^2) ↪ ι, LinearIndependent ℂ (M ∘ s)) := by
  classical
  have hn : finrank ℂ (Operator n) = n^2 := by simp [Operator,finrank_matrix,pow_two]
  rw [determines_iff_span M hp hs]
  constructor
  · let L : Operator n ≃ₗ[ℂ] (Fin n × Fin n → ℂ) :=
      { toFun := fun A j => A j.1 j.2
        invFun := fun v i j => v (i,j)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have he : Set.range (flattened M).row = (L : Operator n →ₗ[ℂ] _) '' Set.range M :=
      Set.range_comp L M
    rw [rank_eq_finrank_span_row,he,← Submodule.map_span,L.finrank_map_eq,← hn]
    exact ⟨fun h => by rw [h,finrank_top],eq_top_of_finrank_eq⟩
  · constructor
    · intro h
      obtain ⟨κ,s,hi,hsp,hl⟩ := exists_linearIndependent' ℂ M
      let : Fintype κ := Fintype.ofInjective s hi
      have hk : Fintype.card κ = n^2 := by
        rw [← finrank_span_eq_card hl,hsp,h,finrank_top,hn]
      exact ⟨(Fintype.equivFinOfCardEq hk).symm.toEmbedding.trans ⟨s,hi⟩,
        hl.comp _ (Fintype.equivFinOfCardEq hk).symm.injective⟩
    · rintro ⟨s,hl⟩
      refine top_unique (le_trans ?_ (span_mono (Set.range_comp_subset_range s M)))
      rw [eq_top_of_finrank_eq (S:=span ℂ (Set.range (M ∘ s))) (by
        rw [finrank_span_eq_card hl,Fintype.card_fin,hn])]

end QatlibQuantumMeasurement.Papers.ProjectiveIC21
