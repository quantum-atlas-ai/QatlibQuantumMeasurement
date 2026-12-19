module

public import Mathlib.LinearAlgebra.Matrix.Stochastic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Finite measurement assignment matrices

Columns index prepared outcomes and rows index recorded outcomes. An inverse
preserves total mass but need not preserve entrywise positivity.
-/

open Matrix Finset

@[expose] public section

namespace QatlibQuantumMeasurement.Concepts.AssignmentMatrix

variable {ι : Type*} [Fintype ι]

/-- Total variation, extended to the signed vectors produced by linear correction. -/
noncomputable def tv (p q : ι → ℝ) : ℝ := (∑ i, |p i - q i|) / 2

/-- The triangle bound also applies before projecting a corrected vector to the simplex. -/
theorem tv_triangle (p q r : ι → ℝ) : tv p r ≤ tv p q + tv q r := by
  unfold tv
  rw [← add_div, ← Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (by norm_num)
  exact Finset.sum_le_sum fun i _ => abs_sub_le _ _ _

/-- The matrix one-norm in the readout convention is the largest absolute column sum. -/
noncomputable def columnNorm [Nonempty ι] (B : Matrix ι ι ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun j => ∑ i, |B i j|

/-- Each corrected basis vector has one-norm bounded by the largest column sum. -/
theorem column_le [Nonempty ι] (B : Matrix ι ι ℝ) (j : ι) :
    ∑ i, |B i j| ≤ columnNorm B :=
  Finset.le_sup' (fun j => ∑ i, |B i j|) (Finset.mem_univ j)

/-- Nonnegativity of the induced one-norm. -/
theorem columnNorm_nonneg [Nonempty ι] (B : Matrix ι ι ℝ) : 0 ≤ columnNorm B :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (column_le B (Classical.arbitrary ι))

/-- Worst-case amplification of a signed vector under classical post-processing. -/
theorem l1_mulVec_le [Nonempty ι] (B : Matrix ι ι ℝ) (x : ι → ℝ) :
    ∑ i, |(B *ᵥ x) i| ≤ columnNorm B * ∑ j, |x j| := by
  calc
    _ ≤ ∑ i, ∑ j, |B i j * x j| := by
      simp only [Matrix.mulVec_apply_eq_sum]
      exact Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j, (∑ i, |B i j|) * |x j| := by
      rw [Finset.sum_comm]
      simp only [abs_mul, Finset.sum_mul]
    _ ≤ _ := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (column_le B j) (abs_nonneg _)

/-- Variation bound without an assumption that the corrected vectors are physical. -/
theorem tv_mulVec_le [Nonempty ι] (B : Matrix ι ι ℝ) (x y : ι → ℝ) :
    tv (B *ᵥ x) (B *ᵥ y) ≤ columnNorm B * tv x y := by
  have h := l1_mulVec_le B (x - y)
  simp only [Matrix.mulVec_sub, Pi.sub_apply] at h
  unfold tv
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by norm_num)

variable [DecidableEq ι]

/-- Exact inversion of assignment noise preserves normalization, including when
the preimage of a finite-frequency vector is signed. -/
theorem solve_preserves_mass {A : Matrix ι ι ℝ} (ha : A ∈ colStochastic ℝ ι)
    {x y : ι → ℝ} (h : A *ᵥ x = y) : ∑ i, x i = ∑ i, y i := by
  rw [← h, sum_mulVec_of_mem_colStochastic ha]

/-- Entrywise form of independent binary readout on all sites. -/
noncomputable def independent (A : ι → Matrix Bool Bool ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  Matrix.of fun x y => ∏ i, A i (x i) (y i)

/-- Independent readout is a classical channel on bit strings. -/
theorem independent_colStochastic {A : ι → Matrix Bool Bool ℝ}
    (ha : ∀ i, A i ∈ colStochastic ℝ Bool) :
    independent A ∈ colStochastic ℝ (ι → Bool) := by
  rw [mem_colStochastic_iff_sum]
  constructor
  · intro x y
    exact prod_nonneg fun i _ => nonneg_of_mem_colStochastic (ha i)
  · intro y
    simp only [independent, of_apply]
    rw [← Fintype.prod_sum (fun i j => A i j (y i))]
    exact Finset.prod_eq_one (fun i _ => sum_col_of_mem_colStochastic (ha i) (y i))

end QatlibQuantumMeasurement.Concepts.AssignmentMatrix
