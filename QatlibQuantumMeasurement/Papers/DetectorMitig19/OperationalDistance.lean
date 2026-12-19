module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Worst-case readout error, Eqs. (15)–(17) and Appendix A of arXiv:1907.08518v2

Every probability vector is the computational-basis distribution of a diagonal
density matrix. The maximizer below is a point mass, hence a pure basis input.
-/

open Matrix Finset QatlibQuantumMeasurement.Concepts.AssignmentMatrix

namespace QatlibQuantumMeasurement.Papers.DetectorMitig19

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma diag_le_one {A : Matrix ι ι ℝ} (ha : A ∈ colStochastic ℝ ι) (i : ι) :
    A i i ≤ 1 := by
  rw [← sum_col_of_mem_colStochastic ha i]
  exact single_le_sum (f := fun j => A j i) (fun _ _ => nonneg_of_mem_colStochastic ha)
    (mem_univ i)

private lemma variation_upper {A : Matrix ι ι ℝ} (ha : A ∈ colStochastic ℝ ι)
    {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    {m : ℝ} (hm : ∀ i, m ≤ A i i) :
    tv (A *ᵥ p) p ≤ 1 - m := by
  have h (i : ι) : |(A *ᵥ p) i - p i| ≤ (A *ᵥ p) i + p i - 2 * (m * p i) := by
    have ha₁ := mul_le_mul_of_nonneg_right (hm i) (hp i)
    have ha₂ := mul_le_mul_of_nonneg_right (diag_le_one ha i) (hp i)
    have ha₃ : A i i * p i ≤ (A *ᵥ p) i :=
      single_le_sum (f := fun j => A i j * p j)
        (fun j _ => mul_nonneg (nonneg_of_mem_colStochastic ha) (hp j)) (mem_univ i)
    rw [abs_le]
    constructor <;> linarith
  have ht := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, sum_add_distrib, sum_mulVec_of_mem_colStochastic ha,
    ← mul_sum, ← mul_sum, hs] at ht
  unfold tv
  linarith

private lemma basis_variation {A : Matrix ι ι ℝ} (ha : A ∈ colStochastic ℝ ι) (j : ι) :
    tv (A *ᵥ Pi.single j 1) (Pi.single j 1) = 1 - A j j := by
  rw [tv, Matrix.mulVec_single_one]
  have h (i : ι) : |A i j - (Pi.single j 1 : ι → ℝ) i| =
      A i j + (if i = j then 1 - 2 * A j j else 0) := by
    by_cases hij : i = j
    · subst i
      rw [Pi.single_eq_same, abs_of_nonpos (sub_nonpos.mpr (diag_le_one ha j)), ite_eq_left rfl]
      ring
    · simp [hij, abs_of_nonneg (nonneg_of_mem_colStochastic ha)]
  simp only [Matrix.col_apply, h, sum_add_distrib, sum_col_of_mem_colStochastic ha]
  simp
  ring

/-- Eq. (16). The worst-case total variation of independent binary readout is
one minus the product of the smaller diagonal entries. An input choosing the
larger local flip probability at each site attains the maximum. -/
public theorem operational_distance_eq16
    (A : ι → Matrix Bool Bool ℝ) (ha : ∀ i, A i ∈ colStochastic ℝ Bool) :
    let p := fun i => A i true false
    let q := fun i => A i false true
    let y := fun i => decide (p i < q i)
    let error := 1 - ∏ i, (1 - max (p i) (q i))
    tv (independent A *ᵥ Pi.single y 1) (Pi.single y 1) = error ∧
    ∀ x : (ι → Bool) → ℝ, (∀ i, 0 ≤ x i) → (∑ i, x i = 1) →
      tv (independent A *ᵥ x) x ≤ error := by
  intro p q y error
  have hd (i : ι) : A i (y i) (y i) = 1 - max (p i) (q i) ∧
      ∀ b, A i (y i) (y i) ≤ A i b b := by
    have hf := sum_col_of_mem_colStochastic (ha i) false
    have ht := sum_col_of_mem_colStochastic (ha i) true
    rw [Fintype.sum_bool] at hf ht
    by_cases h : p i < q i
    · simp only [y, decide_eq_true h, max_eq_right h.le]
      unfold p q at *
      exact ⟨by linarith, fun b => by cases b <;> linarith⟩
    · simp only [y, decide_eq_false h, max_eq_left (le_of_not_gt h)]
      unfold p q at *
      exact ⟨by linarith, fun b => by cases b <;> linarith⟩
  have hy : independent A y y = ∏ i, (1 - max (p i) (q i)) :=
    prod_congr rfl fun i _ => (hd i).1
  have hst := independent_colStochastic ha
  constructor
  · rw [basis_variation hst, hy]
  · intro x hx hs
    unfold error
    rw [← hy]
    exact variation_upper hst hx hs fun z =>
      prod_le_prod₀ (fun i _ => nonneg_of_mem_colStochastic (ha i))
        (fun i _ => (hd i).2 (z i))

/-- Eq. (17) in first-order form. Scaling each local error by t gives derivative
equal to their sum at zero noise. -/
public theorem operational_distance_first_order_eq17 (e : ι → ℝ) :
    HasDerivAt (fun t : ℝ => 1 - ∏ i, (1 - t * e i)) (∑ i, e i) 0 := by
  have h (i : ι) (_ : i ∈ (univ : Finset ι)) :
      HasDerivAt (fun t : ℝ => 1 - t * e i) (-e i) 0 := by
    simpa using (((hasDerivAt_id' (0 : ℝ)).mul_const (e i)).const_sub 1)
  simpa using (HasDerivAt.fun_finsetProd h).const_sub 1

end QatlibQuantumMeasurement.Papers.DetectorMitig19
