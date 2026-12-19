module

public import QatlibQuantumMeasurement.Papers.SchattenConv07.NonCommAndRates

/-!
# Countably indexed matrices in the reference eigenbasis

We use the finite-compression definition of the norms: take the supremum
of Schatten norms over the increasing square corners. The second matrix
need not be diagonal or normal. The limiting argument uses the exact loss
of trace norm in each compression and does not rescale the two inputs.
-/

open Finset Filter Topology Matrix

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

local notation "M" => Matrix ℕ ℕ ℂ

/-- The first m coordinates of an infinite matrix. -/
@[expose] public def corner (A : M) (m : ℕ) : Matrix (Fin m) (Fin m) ℂ :=
  A.submatrix Fin.val Fin.val

/-- The Schatten norm in the countable matrix model. All uses below
establish boundedness of the family under the trace-class hypotheses. -/
@[expose] public noncomputable def cornerNorm (p : ℝ) (A : M) : ℝ :=
  ⨆ m, schattenNorm (corner A m) p

private theorem isometry_cut {m n : ℕ} (e : Fin m → Fin n) (hi : Function.Injective e)
    (A : Matrix (Fin n) (Fin n) ℂ) :
    (A.submatrix e e).traceNorm ≤ A.traceNorm := by
  let U := (1 : Matrix (Fin n) (Fin n) ℂ).submatrix id e
  have hu : U.Isometry := by
    unfold Matrix.Isometry U
    rw [conjTranspose_submatrix,conjTranspose_one,← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      Matrix.one_mul,submatrix_one _ hi]
  have hc : A.submatrix e e = Uᴴ * A * U := by
    unfold U
    rw [conjTranspose_submatrix,conjTranspose_one]
    have h : A = A.submatrix id id := rfl
    conv_rhs => lhs; rhs; rw [h]
    rw [← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id,
      ← Matrix.submatrix_mul _ _ _ _ _ Function.bijective_id, Matrix.one_mul,Matrix.mul_one]
  let P := U * Uᴴ
  have hh : P.IsHermitian := by unfold P; exact Matrix.isHermitian_mul_conjTranspose_self U
  have hpp : P * P = P := by
    unfold P
    rw [← Matrix.mul_assoc,Matrix.mul_assoc U Uᴴ,show Uᴴ * U = 1 from hu,Matrix.mul_one]
  have hu' : @Matrix.Isometry (Fin n) (Fin m) ℂ _ (fun i j => Classical.propDecidable (i = j)) _ _ U := by
    have eq : (fun i j : Fin m => Classical.propDecidable (i = j)) = instDecidableEqFin m := Subsingleton.elim _ _
    rw [eq]; exact hu
  rw [← traceNorm_isometry_left (u := U) (A := A.submatrix e e) hu',← traceNorm_isometry_right (u := U) hu',hc]
  have hp := traceNorm_block_diag_le A P hh hpp
  have h0 := Matrix.traceNorm_nonneg ((1-P) * A * (1-P))
  have heq : U * (Uᴴ * A * U) * Uᴴ = P * A * P := by
    simp only [P,Matrix.mul_assoc]
  rw [heq]
  linarith

/-- Trace norms of increasing finite sections are monotone, so a uniform
bound on the corners defines a finite limiting trace norm. -/
public theorem corner_mono (A : M) : Monotone fun m => (corner A m).traceNorm := by
  intro m n h
  exact isometry_cut (Fin.castLE h) (Fin.castLE_injective h) (corner A n)

private theorem finite_p_le {p : ℝ} (hp : 1 < p) {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) :
    schattenNorm A p ≤ A.traceNorm := by
  have hp0 : 0 < p := by linarith
  let s := singularValues A
  let T := ∑ i, s i
  have hs (i) : 0 ≤ s i := singularValues_nonneg A i
  have ht : 0 ≤ T := Finset.sum_nonneg (fun i _ => hs i)
  have eq (x : ℝ) (hx : 0 ≤ x) : x ^ p = x * x ^ (p - 1) := by
    conv_lhs => rw [show p = 1 + (p-1) by ring,Real.rpow_add_of_nonneg hx zero_le_one
      (by linarith : 0 ≤ p-1), Real.rpow_one]
  have h : ∑ i, s i ^ p ≤ T ^ p := by
    rw [eq T ht]
    conv_rhs => lhs; unfold T
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [eq _ (hs i)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hs i)
      (Finset.single_le_sum (fun j _ => hs j) (Finset.mem_univ i)) (by linarith)) (hs i)
  rw [schattenNorm_eq_sum_singularValues_rpow A hp0,Matrix.traceNorm_eq_sum_singularValues]
  have le := Real.rpow_le_rpow
    (Finset.sum_nonneg (s := Finset.univ) (fun i _ => Real.rpow_nonneg (hs i) p)) h
      (show 0 ≤ 1 / p by positivity)
  rw [one_div,Real.rpow_rpow_inv ht hp0.ne'] at le
  rw [one_div]
  exact le

/-- Both distances have bounded finite sections for a trace-one reference
spectrum and an arbitrary countable matrix of trace norm at most one. -/
public theorem corner_bounded {p : ℝ} (hp : 1 < p)
    {μ : ℕ → ℂ} (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    {A : M} (ha : ∀ m, (corner A m).traceNorm ≤ 1) (m : ℕ) :
    schattenNorm (corner (diagonal μ - A) m) p ≤
      (corner (diagonal μ - A) m).traceNorm ∧
      (corner (diagonal μ - A) m).traceNorm ≤ 2 := by
  refine ⟨finite_p_le hp _,?_⟩
  have he : corner (diagonal μ - A) m =
      diagonal (fun i : Fin m => μ i) + -(corner A m) := by
    ext i j
    simp [corner,diagonal_apply,Fin.val_inj,sub_eq_add_neg]
  rw [he]
  apply (Matrix.traceNorm_add_le _ _).trans
  rw [Matrix.traceNorm_neg,diagonal_trace_norm,Fin.sum_univ_eq_sum_range (fun i => ‖μ i‖)]
  have ht := hs.sum_le_tsum (Finset.range m) (fun i _ => norm_nonneg _)
  linarith [ha m]

end QatlibQuantumMeasurement.Papers.SchattenConv07
