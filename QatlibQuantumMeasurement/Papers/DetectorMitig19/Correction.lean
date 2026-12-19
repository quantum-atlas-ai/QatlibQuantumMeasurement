module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
public import Mathlib.Geometry.Convex.ConvexSpace.CompactSpaceStdSimplex
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Readout correction and the finite-statistics certificate

Equations (8), (9), (12)–(13), and (18)–(28) of arXiv:1907.08518v2.
The empirical concentration bound (23), cited there from Ref. [42], enters
as an explicit input. The propagated bounds do not assume positivity of
the inverse map.
-/

open Matrix MeasureTheory QatlibQuantumMeasurement.Concepts.AssignmentMatrix

namespace QatlibQuantumMeasurement.Papers.DetectorMitig19

variable {ι d : Type*} [Fintype ι] [Fintype d]

/-- Eqs. (8), (19). Classical mixing of effects acts on Born probabilities
by left multiplication, and a residual effect contributes its own trace term. -/
public theorem born_assignment_eq19 (ρ : Matrix d d ℂ) (M Δ : ι → Matrix d d ℂ)
    (A : Matrix ι ι ℝ) :
    (fun i => (ρ * ((∑ j, (A i j : ℂ) • M j) + Δ i)).trace.re) =
      A *ᵥ (fun j => (ρ * M j).trace.re) + fun i => (ρ * Δ i).trace.re := by
  ext i
  simp only [Matrix.mul_add, Finset.mul_sum, Matrix.mul_smul, trace_add, trace_sum,
    trace_smul, smul_eq_mul, Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Pi.add_apply, Matrix.mulVec_apply_eq_sum]

variable [DecidableEq ι]

/-- Eqs. (9) and (20), including the noiseless inverse and exact residual. -/
public theorem inverse_assignment_eq9_20 (A : Matrix ι ι ℝ) (ha : IsUnit A.det)
    (p Δ : ι → ℝ) :
    A⁻¹ *ᵥ (A *ᵥ p) = p ∧ A⁻¹ *ᵥ (A *ᵥ p + Δ) = p + A⁻¹ *ᵥ Δ := by
  simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A ha,
    Matrix.one_mulVec, and_self]

/-- The binary correction in Eqs. (12)–(13), with the exact singularity test. -/
public theorem binary_correction_eq13 (p q : ℝ) :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![1 - p, q; p, 1 - q]
    A.det = 1 - p - q ∧ (IsUnit A.det ↔ 1 - p - q ≠ 0) ∧
      (1 - p - q ≠ 0 → A⁻¹ = (1 - p - q)⁻¹ • !![1 - q, -q; -p, 1 - p]) := by
  intro A
  have hd : A.det = 1 - p - q := by
    rw [Matrix.det_fin_two_of]
    ring
  refine ⟨hd, by rw [hd, isUnit_iff_ne_zero], fun _ => ?_⟩
  rw [Matrix.inv_def, hd, Ring.inverse_eq_inv, Matrix.adjugate_fin_two_of]

variable [Nonempty ι]

/-- Eq. (24). A uniform operational-distance bound specializes to the given
input state; empirical and coherent errors are amplified by the same norm. -/
public theorem correction_certificate_eq24 (A : Matrix ι ι ℝ) (ha : IsUnit A.det)
    (p observed frequencies : ι → ℝ) (η ε : ℝ)
    (hmodel : tv observed (A *ᵥ p) ≤ η) (hsample : tv frequencies observed ≤ ε) :
    tv (A⁻¹ *ᵥ frequencies) p ≤ columnNorm A⁻¹ * (ε + η) := by
  have h := tv_mulVec_le A⁻¹ frequencies (A *ᵥ p)
  rw [(inverse_assignment_eq9_20 A ha p 0).1] at h
  exact h.trans (mul_le_mul_of_nonneg_left
    ((tv_triangle _ observed _).trans (add_le_add hsample hmodel)) (columnNorm_nonneg _))

/-- Eqs. (23)–(24). Transfer the cited confidence event to inverse-corrected
data at the same failure probability. The sample radius is the one printed
in (23) for `card ι` outcomes and `N` independent repetitions. -/
public theorem corrected_confidence_eq23_24 {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Matrix ι ι ℝ) (ha : IsUnit A.det)
    (p observed : ι → ℝ) (frequencies : Ω → ι → ℝ) (η δ : ℝ) (N : ℕ)
    (hmodel : tv observed (A *ᵥ p) ≤ η) :
    let ε := Real.sqrt ((Real.log ((2 : ℝ) ^ Fintype.card ι - 2) - Real.log δ) / (2 * N))
    1 - δ ≤ μ.real {ω | tv (frequencies ω) observed ≤ ε} →
      1 - δ ≤ μ.real {ω | tv (A⁻¹ *ᵥ frequencies ω) p ≤ columnNorm A⁻¹ * (ε + η)} := by
  intro ε h
  exact h.trans (measureReal_mono fun ω hω =>
    correction_certificate_eq24 A ha p observed (frequencies ω) η ε hmodel hω)

/-- Eqs. (25)–(28). A Euclidean closest probability vector exists, and moving
to it adds at most the actual total-variation displacement to the certificate.
The uncorrected data have the separate comparison bound used in Fig. 4. -/
public theorem projected_certificate_eq25_28 (A : Matrix ι ι ℝ) (ha : IsUnit A.det)
    (p observed frequencies : ι → ℝ) (η ε raw : ℝ)
    (hmodel : tv observed (A *ᵥ p) ≤ η) (hsample : tv frequencies observed ≤ ε)
    (hraw : tv observed p ≤ raw) :
    let x := A⁻¹ *ᵥ frequencies
    (∃ q : Convexity.StdSimplex ℝ ι, (∀ y : Convexity.StdSimplex ℝ ι,
      ∑ i, (x i - q.weights i) ^ 2 ≤ ∑ i, (x i - y.weights i) ^ 2) ∧
      tv q.weights p ≤ columnNorm A⁻¹ * (ε + η) + tv q.weights x) ∧
    tv frequencies p ≤ raw + ε := by
  intro x
  have hc : Continuous (fun y : ι → ℝ => ∑ i, (x i - y i) ^ 2) := by fun_prop
  have hs := hc.comp (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ ι).continuous
  obtain ⟨q, _, hmin⟩ := isCompact_univ.exists_isMinOn
    ⟨Convexity.StdSimplex.single (Classical.arbitrary ι), Set.mem_univ _⟩ hs.continuousOn
  refine ⟨⟨q, fun y => hmin (Set.mem_univ y), ?_⟩, ?_⟩
  · rw [add_comm]
    exact (tv_triangle q.weights x p).trans (add_le_add le_rfl
      (correction_certificate_eq24 A ha p observed frequencies η ε hmodel hsample))
  · rw [add_comm]
    exact (tv_triangle frequencies observed p).trans (add_le_add hsample hraw)

end QatlibQuantumMeasurement.Papers.DetectorMitig19
