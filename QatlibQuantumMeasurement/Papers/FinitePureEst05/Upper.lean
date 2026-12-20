module
public import QatlibQuantumMeasurement.Papers.FinitePureEst05.FiniteQuadrature
import Mathlib.Analysis.Matrix.Order
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds

/-! The extra copy in (6) can be put first by permutation invariance. -/
@[expose] public section

namespace QatlibQuantumMeasurement.Papers.FinitePureEst05
open Matrix
open scoped ComplexOrder Kronecker
variable {ι A : Type} [Fintype ι] [DecidableEq ι] [Fintype A]

/-- Joint operator for the report and the measurement effect in (6). -/
noncomputable def joint (N : ℕ) (v : ι → ℂ)
    (E : Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ) :
    Matrix (TensorBasis ι (N+1)) (TensorBasis ι (N+1)) ℂ :=
  let e := Fin.consEquiv (fun _ : Fin (N+1) => ι)
  (ketOperator v ⊗ₖ E).submatrix e.symm e.symm

omit [DecidableEq ι] in
private theorem joint_trace (N : ℕ) (v : ι → ℂ) (hv : (∑ i, Complex.normSq (v i)) = 1)
    (E : Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ) : (joint N v E).trace = E.trace := by
  let e := Fin.consEquiv (fun _ : Fin (N+1) => ι)
  have h : (ketOperator v).trace = 1 := by
    rw [ketOperator, trace_vecMulVec, dotProduct]
    simp only [Pi.star_apply, Complex.star_def, Complex.mul_conj, ← Complex.ofReal_sum, hv,
      Complex.ofReal_one]
  exact (e.symm.sum_comp (fun j => (ketOperator v ⊗ₖ E) j j)).trans
    (show (ketOperator v ⊗ₖ E).trace = E.trace by rw [trace_kronecker, h, one_mul])

private theorem projection_test {D : Type} [DecidableEq D] [Fintype D] {T S : Matrix D D ℂ}
    (ht : T.PosSemidef) (hs : S.IsHermitian ∧ S * S = S) :
    (T * S).trace.re ≤ T.trace.re ∧
      ((T * S).trace.re = T.trace.re ↔ T * S = T) := by
  let P := 1 - S
  have hh : Pᴴ = P := (isHermitian_one.sub hs.1).eq
  have hp : P * P = P := by simp [P, mul_sub, sub_mul, hs.2]
  have hpos := ht.mul_mul_conjTranspose_same P
  have ht' : (P * T * Pᴴ).trace = T.trace - (T * S).trace := by
    rw [trace_mul_cycle, hh, hp, trace_mul_comm, show P = 1-S from rfl, mul_sub,
      mul_one, trace_sub]
  have hz := hpos.trace_nonneg
  rw [ht'] at hz
  refine ⟨sub_nonneg.mp (Complex.nonneg_iff.mp hz).1, ?_, fun h => by rw [h]⟩
  intro he
  have hu : P * T * Pᴴ = 0 := hpos.trace_eq_zero_iff.mp (by
    rw [ht']
    exact Complex.ext (by simp [he]) (Complex.nonneg_iff.mp hz).2.symm)
  have hzero : T * Pᴴ = 0 := by
    apply Matrix.mulVec_injective
    funext x
    rw [Matrix.zero_mulVec, ← Matrix.mulVec_mulVec, ← ht.dotProduct_mulVec_zero_iff,
      Matrix.star_mulVec, conjTranspose_conjTranspose,
      ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hu, zero_mulVec,
      dotProduct_zero]
  rw [hh, show P = 1-S from rfl, mul_sub, mul_one] at hzero
  exact (sub_eq_zero.mp hzero).symm

/-- The arbitrary finite measurement bound (9) with equality characterized
on the joint register. The Haar moment and trace of S_N enter as in (4). -/
theorem mean_upper (N : ℕ) (v : A → ι → ℂ)
    (E : A → Matrix (TensorBasis ι N) (TensorBasis ι N) ℂ)
    (hv : ∀ a, (∑ i, Complex.normSq (v a i)) = 1)
    (he : ∀ a, (E a).PosSemidef) (hs : ∑ a, E a = symmetricProjector ι N)
    (hd : 0 < Fintype.card ι)
    (ht : (symmetricProjector ι N).trace.re = dimensionFactor (Fintype.card ι) N) :
    let F := (∑ a, (joint N (v a) (E a) * symmetricProjector ι (N+1)).trace.re) /
        dimensionFactor (Fintype.card ι) (N+1)
    F ≤ ((N:ℝ)+1)/(N+Fintype.card ι) ∧
    (F = ((N:ℝ)+1)/(N+Fintype.card ι) ↔ ∀ a,
      joint N (v a) (E a) * symmetricProjector ι (N+1) = joint N (v a) (E a)) := by
  let T a := joint N (v a) (E a)
  have hT (a : A) : (T a).PosSemidef :=
    ((Matrix.posSemidef_vecMulVec_self_star (v a)).kronecker (he a)).submatrix _
  have h (a : A) := projection_test (hT a) (symmetricProjector_isProjection ι (N+1))
  have hsum : ∑ a, (T a).trace.re = (dimensionFactor (Fintype.card ι) N : ℝ) := by
    simp only [T, joint_trace _ _ (hv _), ← Complex.re_sum, ← trace_sum, hs, ht]
  have hD : 0 < (dimensionFactor (Fintype.card ι) (N+1) : ℝ) := by
    exact_mod_cast (show 0 < dimensionFactor (Fintype.card ι) (N+1) by
      rw [dimensionFactor, Nat.multichoose_eq]
      exact Nat.choose_pos (by omega))
  dsimp only
  rw [← dimensionFactor_ratio _ N hd, ← hsum,
    div_le_div_iff_of_pos_right hD, div_left_inj' hD.ne']
  refine ⟨Finset.sum_le_sum fun a _ => (h a).1, ?_⟩
  rw [Finset.sum_eq_sum_iff_of_le (fun a _ => (h a).1)]
  exact ⟨fun hh a => (h a).2.mp (hh a (Finset.mem_univ a)),
    fun hh a _ => (h a).2.mpr (hh a)⟩

end QatlibQuantumMeasurement.Papers.FinitePureEst05
