module

public import QatlibQuantumMeasurement.Papers.CSQST10.Bernstein
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Tactic.NoncommRing

/-!
# Deviation of the projected sampler

Equation (10) of arXiv:0909.3304v4. In an orthonormal basis of the tangent
space T the positive summands are scaled to have mean identity. Their
dimension is strictly less than 2dr and their one-draw norm is at most
2dr. The actual centered variance can be much smaller. We bound it
before choosing the parameter in the trace estimate.
-/

open Matrix Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

namespace QatlibQuantumMeasurement.Papers.CSQST10

variable {D : ℕ} [NeZero D] {α : Type} [Fintype α]
local notation "M" => Matrix (Fin D) (Fin D) ℂ

private lemma center_bound (Y : M) (h : 0 ≤ Y) (B : ℝ) (hb : 1 ≤ B)
    (hy : ‖Y‖ ≤ B) : Y^2 ≤ B • Y ∧ ‖Y - 1‖ ≤ B := by
  have hs : IsSelfAdjoint Y := .of_nonneg h
  have hn (x : ℝ) (hx : x ∈ spectrum ℝ Y) : 0 ≤ x ∧ x ≤ B := by
    refine ⟨?_, (Real.le_norm_self _).trans ((spectrum.norm_le_norm_of_mem hx).trans hy)⟩
    have hp := Matrix.nonneg_iff_posSemidef.mp h
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i,rfl⟩ := hx
    exact hp.eigenvalues_nonneg _
  constructor
  · rw [← cfc_pow_id (R := ℝ) Y 2 hs, ← cfc_const_mul_id B Y hs, cfc_le_iff _ _ _ (ha := hs)]
    intro x hx
    have hh := hn x hx
    rw [sq]
    exact mul_le_mul_of_nonneg_right hh.2 hh.1
  have he : spectrum ℝ (Y-1) = (fun x : ℝ => x-1) '' spectrum ℝ Y := by
    rw [← cfc_map_spectrum _ _ hs, cfc_sub (fun x : ℝ => x) (fun _ => 1) Y,
      cfc_const _ Y hs, cfc_id' _ _ hs, map_one]
  have hor := CStarAlgebra.norm_or_neg_norm_mem_spectrum (Y-1) (hs.sub (by simp [IsSelfAdjoint]))
  rw [he] at hor
  rcases hor with ⟨x,hx,he⟩ | ⟨x,hx,he⟩ <;>
    change x-1 = _ at he <;> linarith [(hn x hx).1, (hn x hx).2]

/-- Centering a positive sampler of mean identity. Both the one-draw
norm and the centered operator variance are bounded by B. -/
public theorem projected_variance (p : FinDist α) (Y : α → M) (B : ℝ) (hb : 1 ≤ B)
    (hy : ∀ i, 0 ≤ Y i) (hn : ∀ i, ‖Y i‖ ≤ B) (hm : ∑ i, p.prob i • Y i = 1) :
    let X := fun i => Y i - 1
    (∑ i, p.prob i • X i) = 0 ∧ (∀ i, ‖X i‖ ≤ B) ∧
    finiteMatrixSecond p X = finiteMatrixSecond p Y - 1 ∧ ‖finiteMatrixSecond p X‖ ≤ B := by
  intro X
  have hf (i : α) := center_bound _ (hy i) B hb (hn i)
  have hid : ∑ i, p.prob i • (1:M) = 1 := by rw [← sum_smul,p.sum_one,one_smul]
  have hz : ∑ i, p.prob i • X i = 0 := by
    simp only [X, smul_sub, sum_sub_distrib, hm, hid, sub_self]
  have he : finiteMatrixSecond p X = finiteMatrixSecond p Y - 1 := by
    have h (i : α) : (X i)^2 = Y i^2 - Y i - X i := by unfold X; noncomm_ring
    simp only [finiteMatrixSecond, h, smul_sub, sum_sub_distrib, hm, hz, sub_zero]
  refine ⟨hz,fun i => (hf i).2,he,?_⟩
  have hp : 0 ≤ finiteMatrixSecond p X :=
    sum_nonneg fun i _ => smul_nonneg (p.nonneg i)
      ((IsSelfAdjoint.of_nonneg (hy i)).sub (by simp [IsSelfAdjoint])).sq_nonneg
  rw [CStarAlgebra.norm_le_iff_le_algebraMap _ (zero_le_one.trans hb) hp, he,
    Algebra.algebraMap_eq_smul_one]
  apply (sub_le_self _ zero_le_one).trans
  calc
    _ ≤ ∑ i, p.prob i • (B • Y i) := sum_le_sum fun i _ =>
      smul_le_smul_of_nonneg_left (hf i).1 (p.nonneg i)
    _ = B • (1:M) := by simp_rw [smul_comm (p.prob _) B, ← smul_sum, hm]

/-- The finite record version of (10), including deviation t. The
frame hypotheses are positivity, the tangent dimension bound, the
uniform projected norm estimate and the first-moment identity. -/
public theorem projected_sample_eq10 (p : FinDist α) (Y : α → M)
    (d r m : ℕ) (hm : 0 < m) (hD : D < 2*d*r) (t : ℝ) (ht : 0 < t) (ht' : t ≤ 2)
    (hy : ∀ i, 0 ≤ Y i) (hn : ∀ i, ‖Y i‖ ≤ 2 * d * (r:ℝ))
    (hu : ∑ i, p.prob i • Y i = 1) :
    p.probEvent (fun z : Fin m → α =>
      t ≤ ‖(m:ℝ)⁻¹ • (∑ j, Y (z j)) - 1‖) <
      4 * d * r * Real.exp (-(t^2) * ((m:ℝ)/(d*r)) / 8) := by
  let B : ℝ := 2*d*r
  have hb : 1 ≤ B := by unfold B; exact_mod_cast (show 1 ≤ 2*d*r by omega)
  have hB : 0 < B := zero_lt_one.trans_le hb
  let X := fun i => Y i - 1
  obtain ⟨hz,hx,_,hv⟩ := projected_variance p Y B hb hy hn hu
  have ha (i : α) : (X i).IsHermitian := (IsSelfAdjoint.of_nonneg (hy i)).sub (by simp [IsSelfAdjoint])
  have hm' : (0:ℝ) < m := by exact_mod_cast hm
  have hR (i : α) : (m:ℝ)*t*‖X i‖ ≤ 2*m*B := by
    rw [mul_comm (2:ℝ)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ht' hm'.le) (hx i)
      (norm_nonneg _) (by positivity)
  have h := variance_bernstein_eq9 p X ha hz m hm (m*t) (by positivity) B hB hv hR
  have he (z : Fin m → α) :
      t ≤ ‖(m:ℝ)⁻¹ • (∑ j, Y (z j)) - 1‖ ↔ (m:ℝ)*t ≤ ‖∑ j, X (z j)‖ := by
    have ha : (m:ℝ)⁻¹ • (∑ j, Y (z j)) - 1 = (m:ℝ)⁻¹ • ∑ j, X (z j) := by
      simp only [X, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ m (1:M), smul_smul, inv_mul_cancel₀ hm'.ne', one_smul]
    rw [ha, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm'), le_inv_mul_iff₀ hm']
  simp_rw [he]
  refine h.trans_lt ?_
  have hd : (0:ℝ) < d := by exact_mod_cast (show 0 < d by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hD)
  have hr : (0:ℝ) < r := by exact_mod_cast (show 0 < r by by_contra! H; simp [Nat.eq_zero_of_le_zero H] at hD)
  rw [show -((m*t)^2)/(4*m*B) = -(t^2) * ((m:ℝ)/(d*r)) / 8 by
    unfold B; field_simp; ring]
  exact mul_lt_mul_of_pos_right (by linarith [show (D:ℝ) < 2*d*(r:ℝ) by exact_mod_cast hD])
    (Real.exp_pos _)

end QatlibQuantumMeasurement.Papers.CSQST10
