module

public import QatlibQuantumMeasurement.Papers.DetectorMitig19.Correction
public import QatlibQuantumMeasurement.Concepts.DualFrameTomography
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Data.Matrix.Basis

/-!
# Calibrating the classical part of a noisy detector

The classical channel in Fig. 4 of arXiv:1907.08518v2 is obtained by reconstructing
the effects and retaining their diagonals. The exact-data calculation here uses
a spanning probe frame. It requires no positivity of the inverse.
-/

open Matrix QatlibQuantumMeasurement.Concepts.AssignmentMatrix
open QatlibQuantumMeasurement.Concepts.DualFrameTomography
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.DetectorMitig19

variable {n : ℕ} {ι : Type*} [Fintype ι]

/-- The exponential part of the QDT comparison in §3.3. A probe family
spanning the operator space must include at least d² states. In particular
the number of states for a full n-qubit detector grows at least as 4^n. -/
public theorem full_detector_probe_count
    (R : ι → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (hspan : Submodule.span ℂ (Set.range R) = ⊤) :
    4 ^ n ≤ Fintype.card ι := by
  have h := finrank_range_le_card (R := ℂ) R
  change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range R)) ≤ Fintype.card ι at h
  rw [hspan, finrank_top, Module.finrank_matrix] at h
  simpa [← mul_pow, show (2 : ℕ) * 2 = 4 from rfl] using h

/-- Probe data determine each effect uniquely even for redundant spanning
families. Expanding a transposed matrix unit extracts a single entry. -/
public theorem detector_identifiable
    (R : ι → Matrix (Fin n) (Fin n) ℂ)
    (hspan : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∃ c : ι → ℂ, X = ∑ j, c j • R j)
    (M N : Matrix (Fin n) (Fin n) ℂ) (h : bornProb R M = bornProb R N) :
    M = N := by
  ext i j
  obtain ⟨c, hc⟩ := hspan (single j i 1)
  have he (X : Matrix (Fin n) (Fin n) ℂ) : X i j = ∑ k, c k * bornProb R X k := by
    calc
      _ = (single j i 1 * X).trace := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
        rw [Finset.sum_eq_single j]
        · simp
        · intro k _ hkj
          simp [Ne.symm hkj]
        · simp
      _ = _ := by
        rw [hc]
        simp only [Finset.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul,
          smul_eq_mul, bornProb]
  rw [he M, he N, h]

variable [DecidableEq ι]

/-- First two stages of Fig. 4. With exact probe responses, an invertible Gram
matrix and a spanning probe family, the reconstructed effects are the actual
effects. Their diagonal entries give a nonnegative column-stochastic channel. -/
public theorem detector_calibration
    (R : ι → Matrix (Fin n) (Fin n) ℂ) (G : Matrix ι ι ℂ)
    (hG : overlapMatrix R * G = 1)
    (hspan : ∀ X : Matrix (Fin n) (Fin n) ℂ, ∃ c : ι → ℂ, X = ∑ j, c j • R j)
    (M : Fin n → Matrix (Fin n) (Fin n) ℂ)
    (hm : ∀ i, (M i).PosSemidef) (hc : ∑ i, M i = 1) :
    let recovered := fun i => reconstruct (dualFromInverse G R) (bornProb R (M i))
    let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => (recovered i j j).re
    recovered = M ∧ A ∈ colStochastic ℝ (Fin n) ∧
      ∀ j i, ((single j j 1 : Matrix (Fin n) (Fin n) ℂ) * M i).trace.re = A i j := by
  intro recovered A
  have he : recovered = M := funext fun i =>
    reconstruct_bornProb (gram_dual_isDualFrame_of_span hG hspan) (M i)
  refine ⟨he, ?_, ?_⟩
  · unfold A
    rw [he, mem_colStochastic_iff_sum]
    constructor
    · intro i j
      exact (Complex.nonneg_iff.mp (show 0 ≤ M i j j from (hm i).diag_nonneg)).1
    · intro j
      simp only [of_apply, ← Complex.re_sum, ← Matrix.sum_apply, hc, Matrix.one_apply_eq,
        Complex.one_re]
  · intro j i
    unfold A
    rw [he, of_apply]
    congr 1
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply]
    rw [Finset.sum_eq_single j]
    · simp
    · intro k _ hkj
      simp [Ne.symm hkj]
    · simp

/-- Eq. (15) and §3.3. For independent noise the collection of single-site
calibrations determines the action of the full channel on every input. The
full assignment table has 2^n columns, while the local table has 2n. -/
public theorem independent_calibration_count
    (A : Fin n → Matrix Bool Bool ℝ) (ha : ∀ i, A i ∈ colStochastic ℝ Bool) :
    independent A ∈ colStochastic ℝ (Fin n → Bool) ∧
    (∀ (x : (Fin n → Bool) → ℝ) y, (independent A *ᵥ x) y =
      ∑ z : Fin n → Bool, (∏ i, A i (y i) (z i)) * x z) ∧
    Fintype.card (Fin n → Bool) = 2 ^ n ∧ Fintype.card (Fin n × Bool) = n * 2 := by
  refine ⟨independent_colStochastic ha, fun _ _ => rfl, ?_, ?_⟩ <;> simp

end QatlibQuantumMeasurement.Papers.DetectorMitig19
