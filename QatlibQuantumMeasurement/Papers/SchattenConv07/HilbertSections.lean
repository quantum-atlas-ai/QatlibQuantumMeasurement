module

public import QatlibQuantumMeasurement.Papers.SchattenConv07.NoncommutingLimit
public import Mathlib.Analysis.InnerProductSpace.l2Space
import Qatlib.Foundations.Operator.Norms.SchattenDiamond.SchattenNorm.RectangularNorm

/-!
# Moving a trace bound from the spectral coordinates to arbitrary sections

Let B be an operator on a Hilbert space. We approximate each finite
orthonormal family by its projections onto increasing spectral sections.
Bessel's inequality makes the coordinate matrices contractions. The
finite trace dual formula passes the estimate to the limit.
-/

open Matrix Filter Topology
open scoped InnerProductSpace Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {n : ℕ}

@[expose] public noncomputable def block {ι : Type*} (A : H →L[ℂ] H) (e : ι → H) :
    Matrix ι ι ℂ := Matrix.of fun i j => ⟪e i, A (e j)⟫_ℂ

/-- A bound on all finite orthogonal sections, in arbitrary bases. -/
@[expose] public def SchattenBound (p : ℝ) (A : H →L[ℂ] H) (c : ℝ) : Prop :=
  ∀ (k : ℕ) (v : Fin k → H), Orthonormal ℂ v → schattenNorm (block A v) p ≤ c

private noncomputable def coeff (b : HilbertBasis ℕ ℂ H) (v : Fin n → H) (m : ℕ) :
    Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j => ⟪b i, v j⟫_ℂ

private theorem coeff_norm (b : HilbertBasis ℕ ℂ H) {v : Fin n → H}
    (hv : Orthonormal ℂ v) (m : ℕ) : ‖coeff b v m‖ ≤ 1 := by
  rw [Matrix.l2_opNorm_def]
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  let y := ∑ j, x j • v j
  have he : ‖y‖^2 = ‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,InnerProductSpace.norm_sq_eq_re_inner (𝕜 := ℂ)]
    unfold y
    rw [hv.inner_sum,map_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_comm,Complex.mul_conj,Complex.normSq_eq_norm_sq]
    exact RCLike.ofReal_re _
  have h := (b.orthonormal.comp (fun i : Fin m => i.val) Fin.val_injective).sum_inner_products_le
    (s := Finset.univ) y
  rw [he] at h
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.norm_sq_eq]
  change (∑ i, ‖((coeff b v m) *ᵥ x.ofLp) i‖ ^ 2) ≤ _
  simpa only [Function.comp_apply,y,inner_sum,inner_smul_right,mul_comm,
    coeff,Matrix.mulVec,dotProduct,of_apply] using h

private theorem finite_compression {m : ℕ} (U : Matrix (Fin m) (Fin n) ℂ)
    (hu : ‖U‖ ≤ 1) (X : Matrix (Fin m) (Fin m) ℂ) :
    (Uᴴ * X * U).traceNorm ≤ X.traceNorm := by
  open Qatlib.Foundations.SchattenDiamond.SchattenNorm in
  have a := Qatlib.Foundations.SchattenDiamond.SchattenNorm.schattenNorm_mul_le
    .one .infinity .one Uᴴ X (by simp [Exponent.reciprocal,Exponent.one])
  open Qatlib.Foundations.SchattenDiamond.SchattenNorm in
  have b := Qatlib.Foundations.SchattenDiamond.SchattenNorm.schattenNorm_mul_le
    .one .one .infinity (Uᴴ * X) U (by simp [Exponent.reciprocal,Exponent.one])
  simp only [Qatlib.Foundations.SchattenDiamond.SchattenNorm.schattenNorm_one,
    Qatlib.Foundations.SchattenDiamond.SchattenNorm.schattenNorm_infinity,
    Matrix.l2_opNorm_conjTranspose] at a b
  exact b.trans ((mul_le_of_le_one_right (traceNorm_nonneg _) hu).trans
    (a.trans (mul_le_of_le_one_left (traceNorm_nonneg _) hu)))

private theorem section_limit (A : H →L[ℂ] H) (b : HilbertBasis ℕ ℂ H)
    (v : Fin n → H) (i j : Fin n) :
    Tendsto (fun m => ((coeff b v m)ᴴ * corner (block A b) m * coeff b v m) i j)
      atTop (𝓝 (block A v i j)) := by
  let w (k : Fin n) (m : ℕ) := ∑ r : Fin m, ⟪b r,v k⟫_ℂ • b r
  have hw (k : Fin n) : Tendsto (w k) atTop (𝓝 (v k)) := by
    apply (b.hasSum_repr (v k)).tendsto_sum_nat.congr
    intro m
    simp only [w,HilbertBasis.repr_apply_apply]
    exact (Fin.sum_univ_eq_sum_range (fun r => ⟪b r,v k⟫_ℂ • b r) m).symm
  apply ((hw i).inner (𝕜 := ℂ) (A.continuous.continuousAt.tendsto.comp (hw j))).congr
  intro m
  simp only [Function.comp_apply,w,map_sum,map_smul,inner_sum,sum_inner,inner_smul_left,
    inner_smul_right,Matrix.mul_apply,corner,block,coeff,submatrix_apply,of_apply,
    conjTranspose_apply,Complex.star_def,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  apply Finset.sum_congr rfl
  intro l _
  ring

/-- It suffices to bound all leading compressions in one Hilbert basis
to control the trace norm of every finite orthogonal compression. -/
public theorem basis_trace_bound {A : H →L[ℂ] H} (b : HilbertBasis ℕ ℂ H)
    {c : ℝ} (hc : ∀ m, (corner (block A b) m).traceNorm ≤ c) :
    SchattenBound 1 A c := by
  intro k v hv
  rw [schattenNorm_one_eq_traceNorm]
  obtain ⟨U,hU⟩ := (Matrix.traceNorm_eq_max_re_tr_U (block A v)).1
  rw [← hU]
  let X := fun m => (coeff b v m)ᴴ * corner (block A b) m * coeff b v m
  have ht : Tendsto (fun m => (U.val * X m).trace) atTop (𝓝 (U.val * block A v).trace) := by
    simp only [trace,diag_apply,mul_apply]
    refine tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ => ?_
    exact (section_limit A b v j i).const_mul _
  apply le_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp ht)
  refine Eventually.of_forall fun m => ?_
  have he : (U.val * X m).trace.re ≤ (X m).traceNorm :=
    (Matrix.traceNorm_eq_max_re_tr_U _).2 ⟨U,rfl⟩
  exact he.trans ((finite_compression _ (coeff_norm b hv m) _).trans (hc m))

end QatlibQuantumMeasurement.Papers.SchattenConv07
