module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Matrix.PosDef

/-!
# Subadditivity of operational distance, Appendix A, Eq. (38)

The joint input is arbitrary and may be entangled. The intermediate
measurement is M₁ ⊗ N₂. We keep the conditioned operators subnormalized,
so zero-probability branches in Eq. (43) need no special convention.
-/

open Matrix Finset QatlibQuantumMeasurement.Concepts.AssignmentMatrix
open scoped MatrixOrder ComplexOrder Kronecker Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.DetectorMitig19

variable {a b i j : Type*} [Fintype a] [Fintype b] [Fintype i] [Fintype j]
  [DecidableEq a] [DecidableEq b]

/-- Born distribution for the supplied effects. -/
public noncomputable def outcomes (ρ : Matrix a a ℂ) (M : i → Matrix a a ℂ) :
    i → ℝ := fun k => (ρ * M k).trace.re

/-- An upper bound in the operational distance of Eq. (4). -/
public def OpBound (M N : i → Matrix a a ℂ) (D : ℝ) : Prop :=
  ∀ ρ : Matrix a a ℂ, ρ.PosSemidef → ρ.trace = 1 → tv (outcomes ρ M) (outcomes ρ N) ≤ D

omit [DecidableEq a] in
private lemma homogeneous {M N : i → Matrix a a ℂ} {D : ℝ} (h : OpBound M N D)
    (σ : Matrix a a ℂ) (hs : σ.PosSemidef) :
    tv (outcomes σ M) (outcomes σ N) ≤ σ.trace.re * D := by
  by_cases hz : σ = 0
  · simp [hz, tv, outcomes]
  have ht := Complex.nonneg_iff.mp hs.trace_nonneg
  have hp : 0 < σ.trace.re := by
    refine lt_of_le_of_ne ht.1 fun he => hz (hs.trace_eq_zero_iff.mp ?_)
    exact Complex.ext he.symm ht.2.symm
  have he : ((σ.trace.re)⁻¹ • σ).trace = 1 := by
    rw [Matrix.trace_smul, Complex.real_smul, Complex.ofReal_inv,
      show (σ.trace.re : ℂ) = σ.trace by exact Complex.ext rfl ht.2]
    exact inv_mul_cancel₀ (hs.trace_eq_zero_iff.not.mpr hz)
  have hb := h _ (hs.smul (inv_nonneg.mpr hp.le)) he
  have heq : tv (outcomes (σ.trace.re⁻¹ • σ) M) (outcomes (σ.trace.re⁻¹ • σ) N) =
      σ.trace.re⁻¹ * tv (outcomes σ M) (outcomes σ N) := by
    simp only [tv, outcomes, Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, ← mul_sub,
      abs_mul, abs_of_nonneg (inv_nonneg.mpr hp.le), ← Finset.mul_sum, mul_div_assoc]
  rw [heq, inv_mul_le_iff₀ hp] at hb
  exact hb

omit [DecidableEq b] in
private lemma partial_pairing (Y : Matrix (a × b) (a × b) ℂ) (B : Matrix b b ℂ) :
    ((∑ k : a, Y.submatrix (fun t => (k,t)) (fun t => (k,t))) * B).trace =
      (Y * ((1 : Matrix a a ℂ) ⊗ₖ B)).trace := by
  rw [Finset.sum_mul, Matrix.trace_sum]
  simp [Matrix.trace, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.one_apply, ite_mul, mul_ite]

private lemma condition (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef)
    {A : Matrix a a ℂ} (ha : A.PosSemidef) :
    ∃ σ : Matrix b b ℂ, σ.PosSemidef ∧ ∀ B : Matrix b b ℂ,
      (σ * B).trace = (ρ * (A ⊗ₖ B)).trace := by
  obtain ⟨X, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha.nonneg
  let K := X ⊗ₖ (1 : Matrix b b ℂ)
  let Y := K * ρ * Kᴴ
  have hy : Y.PosSemidef := hρ.mul_mul_conjTranspose_same K
  refine ⟨∑ k : a, Y.submatrix (fun t => (k,t)) (fun t => (k,t)),
    posSemidef_sum _ (fun k _ => hy.submatrix _), fun B => ?_⟩
  rw [partial_pairing]
  unfold Y
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm K, Matrix.mul_assoc]
  simp only [K, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← mul_kronecker_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.star_eq_conjTranspose]

omit [DecidableEq a] [DecidableEq b] in
private lemma swap_trace (ρ : Matrix (a × b) (a × b) ℂ) (A : Matrix a a ℂ) (B : Matrix b b ℂ) :
    ((ρ.submatrix (Equiv.prodComm b a) (Equiv.prodComm b a)) * (B ⊗ₖ A)).trace =
      (ρ * (A ⊗ₖ B)).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.submatrix_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.kronecker_apply]
  rw [Finset.sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  rw [Finset.sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by rw [mul_comm (B _ _) (A _ _)]

/-- The joint Born law with both factors of the same detector. -/
public noncomputable def jointOutcomes (ρ : Matrix (a × b) (a × b) ℂ)
    (M : i → Matrix a a ℂ) (N : j → Matrix b b ℂ) : i × j → ℝ :=
  outcomes ρ (fun x => M x.1 ⊗ₖ N x.2)

private lemma second_site
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1)
    (L : i → Matrix a a ℂ) (hL : ∀ k, (L k).PosSemidef) (hc : ∑ k, L k = 1)
    {M N : j → Matrix b b ℂ} {D : ℝ} (h : OpBound M N D) :
    tv (jointOutcomes ρ L M) (jointOutcomes ρ L N) ≤ D := by
  let t := fun k => (ρ * (L k ⊗ₖ (1 : Matrix b b ℂ))).trace.re
  have ht' : ∑ k, t k = 1 := by
    have hsum : ∑ k, L k ⊗ₖ (1 : Matrix b b ℂ) = 1 := by
      rw [← Matrix.one_kronecker_one]
      ext ⟨u,v⟩ ⟨w,z⟩
      rw [Matrix.sum_apply]
      simp only [Matrix.kronecker_apply, ← Finset.sum_mul,
        ← Matrix.sum_apply, hc]
    unfold t
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.mul_sum, hsum, Matrix.mul_one, ht]
    rfl
  have hi (k : i) :
      (∑ l, |jointOutcomes ρ L M (k,l) - jointOutcomes ρ L N (k,l)|) / 2 ≤ t k * D := by
    obtain ⟨σ, hσ, he⟩ := condition ρ hρ (hL k)
    have htσ := he 1
    rw [Matrix.mul_one] at htσ
    simpa only [tv, outcomes, he, htσ, t, jointOutcomes] using homogeneous h σ hσ
  unfold tv
  rw [Fintype.sum_prod_type, Finset.sum_div]
  exact (Finset.sum_le_sum (fun k _ => hi k)).trans_eq (by
    rw [← Finset.sum_mul, ht', one_mul])

/-- Eq. (38) in upper-bound form. Any two bounds valid for every single-site
input give their sum as a bound for every joint state. The unchanged first
and second factors used in the triangle inequality must be POVMs. -/
public theorem operational_distance_subadditive_eq38
    (M N : i → Matrix a a ℂ) (P Q : j → Matrix b b ℂ) (D₁ D₂ : ℝ)
    (hm : ∀ k, (M k).PosSemidef) (hM : ∑ k, M k = 1)
    (hq : ∀ l, (Q l).PosSemidef) (hQ : ∑ l, Q l = 1)
    (h₁ : OpBound M N D₁) (h₂ : OpBound P Q D₂)
    (ρ : Matrix (a × b) (a × b) ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) :
    tv (jointOutcomes ρ M P) (jointOutcomes ρ N Q) ≤ D₁ + D₂ := by
  let e := Equiv.prodComm b a
  have ht' : (ρ.submatrix e e).trace = 1 := by
    unfold Matrix.trace
    change (∑ k, ρ.diag (e k)) = 1
    rw [Equiv.sum_comp e ρ.diag]
    exact ht
  refine (tv_triangle _ (jointOutcomes ρ M Q) _).trans ?_
  rw [add_comm D₁]
  refine add_le_add (second_site ρ hρ ht M hm hM h₂) ?_
  have hb := second_site _ (hρ.submatrix e) ht' Q hq hQ h₁
  unfold tv at hb ⊢
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  rw [Fintype.sum_prod_type] at hb
  simpa only [e, jointOutcomes, outcomes, swap_trace] using hb

end QatlibQuantumMeasurement.Papers.DetectorMitig19
