module
public import QatlibQuantumMeasurement.Papers.DerkaFinite97.AngularDesign
import Mathlib.Tactic.LinearCombination

/-! The nondegenerate spectrum 0, 1, 3 in the extension step of Eq. (6). -/
@[expose] public section

namespace QatlibQuantumMeasurement.Papers.DerkaFinite97

open scoped ComplexConjugate

/-- The three required Fourier cancellations are incompatible even for
arbitrary nonzero complex numbers, hence also for subgroup phases. -/
theorem sparse_generator_obstruction (z : Fin 3 → ℂ) (hz : ∀ s, z s ≠ 0) :
    ¬ ((∑ s, z s) = 0 ∧ (∑ s, z s ^ 2) = 0 ∧ (∑ s, z s ^ 3) = 0) := by
  rintro ⟨one, two, three⟩
  simp only [Fin.sum_univ_three] at one two three
  have h : 6 * z 0 * z 1 * z 2 = 0 := by
    linear_combination (z 0 + z 1 + z 2)^2 * one - 3 * (z 0 + z 1 + z 2) * two +
      2 * three
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (hz 0)) (hz 1)) (hz 2)) h

end QatlibQuantumMeasurement.Papers.DerkaFinite97
