module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts
public import QatlibQuantumMeasurement.Papers.InlinePhoton18.DetectorBound

/-!
# Eq. (4), the linear system for real coincidence data

The trace expansion is linear over the proposed real coordinates.
Reality follows when the combined detector effect is Hermitian.
-/

open Matrix Complex
open scoped ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

private theorem real_trace {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((A * B).trace.re : ℝ) : ℂ) = (A * B).trace := by
  have h : conj (A * B).trace = (A * B).trace := by
    rw [← Complex.star_def, ← trace_conjTranspose, conjTranspose_mul, hB.eq, hA.eq,
      trace_mul_comm]
  apply Complex.ext
  · simp
  · have hh := congrArg Complex.im h
    simp at hh ⊢
    linarith

/-- Given Hermitian coordinates and Hermitian coincidence observables,
the real matrix with rows indexed by detector subsets gives the full
trace, including its reality. -/
public theorem coincidence_matrix_eq4 {ι : Type*} [Fintype ι] (M N : ℕ)
    (R : Fin (parameterCount N) → Matrix ι ι ℂ)
    (E : Coincidence M N → Matrix ι ι ℂ)
    (hR : ∀ i, (R i).IsHermitian) (hE : ∀ j, (E j).IsHermitian) :
    ∃ B : Matrix (Coincidence M N) (Fin (parameterCount N)) ℝ,
      ∀ (r : Fin (parameterCount N) → ℝ) j,
      ((∑ i, (r i : ℂ) • R i) * E j).trace = ((B.mulVec r j : ℝ) : ℂ) := by
  refine ⟨fun j i => (R i * E j).trace.re, ?_⟩
  intro r j
  change _ = ((∑ i, (R i * E j).trace.re * r i : ℝ) : ℂ)
  rw [Finset.sum_mul, Matrix.trace_sum, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.ofReal_mul,
    real_trace (hR i) (hE j), mul_comm]

end QatlibQuantumMeasurement.Papers.InlinePhoton18
