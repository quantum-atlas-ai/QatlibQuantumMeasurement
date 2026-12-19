module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Probability.Moments.Variance
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Fixed-matrix readout uncertainty, §IV of arXiv:2108.12518v1

The inverse may be evaluated through solves. The variance argument treats
the chosen matrix as fixed for the shots to which it is applied.
-/

open Matrix Finset MeasureTheory ProbabilityTheory
open QatlibQuantumMeasurement.Concepts.AssignmentMatrix

namespace QatlibQuantumMeasurement.Papers.ScalReadout21

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The direct solve in §I preserves mass even for signed solutions. -/
public theorem inverse_preserves_total (A : Matrix K K ℝ) (p : K → ℝ)
    (ha : A ∈ colStochastic ℝ K) (hi : IsUnit A.det) :
    A *ᵥ (A⁻¹ *ᵥ p) = p ∧ ∑ i, (A⁻¹ *ᵥ p) i = ∑ i, p i := by
  have h : A *ᵥ (A⁻¹ *ᵥ p) = p := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hi, Matrix.one_mulVec]
  exact ⟨h, solve_preserves_mass ha h⟩

variable [Nonempty K]

/-- Each one-norm probe obtained by solving the reduced system on a unit
one-norm input is a lower bound on the overhead after squaring (§IV). -/
public theorem inverse_probe_le_overhead (A : Matrix K K ℝ) (hi : IsUnit A.det)
    (x y : K → ℝ) (hx : ∑ i, |x i| = 1) (hsol : A *ᵥ y = x) :
    (∑ i, |y i|) ^ 2 ≤ columnNorm A⁻¹ ^ 2 := by
  have h := l1_mulVec_le A⁻¹ x
  rw [hx, mul_one, ← hsol, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hi,
    Matrix.one_mulVec] at h
  exact pow_le_pow_left₀ (sum_nonneg fun _ _ => abs_nonneg _) h 2

/-- Fixed-matrix standard-deviation bound in §IV. The diagonal observable
has entries in [−1,1]. The measured strings need only be pairwise independent.
The squared norm here is the actual overhead, not its lower estimate. -/
public theorem corrected_standard_deviation
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    [MeasurableSpace K] [MeasurableSingletonClass K]
    (A : Matrix K K ℝ) (hi : IsUnit A.det)
    (obs : K → ℝ) (ho : ∀ i, |obs i| ≤ 1)
    {s : ℕ} (hs : 0 < s) (shots : Fin s → Ω → K)
    (hm : ∀ i, Measurable (shots i)) (hind : Pairwise fun i j => IndepFun (shots i) (shots j) μ) :
    let score := fun k => ∑ i, obs i * A⁻¹ i k
    let estimate := fun ω => (s : ℝ)⁻¹ * ∑ j, score (shots j ω)
    let M := columnNorm A⁻¹ ^ 2
    (∀ k, A *ᵥ (A⁻¹ *ᵥ Pi.single k 1) = Pi.single k 1) ∧
      Real.sqrt (variance estimate μ) ≤ Real.sqrt (M / s) := by
  intro score estimate M
  refine ⟨fun k => by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hi, Matrix.one_mulVec], ?_⟩
  let C := columnNorm A⁻¹
  let X := fun j => score ∘ shots j
  have hbound (k : K) : |score k| ≤ C := by
    calc
      _ ≤ ∑ i, |obs i * A⁻¹ i k| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, |A⁻¹ i k| := Finset.sum_le_sum fun i _ => by
        rw [abs_mul]
        exact mul_le_of_le_one_left (abs_nonneg _) (ho i)
      _ ≤ _ := column_le _ _
  have hscore : Measurable score := measurable_of_finite _
  have hmeas (i : Fin s) : Measurable (X i) := hscore.comp (hm i)
  have he (i : Fin s) : ∀ᵐ ω ∂μ, X i ω ∈ Set.Icc (-C) C :=
    Filter.Eventually.of_forall fun ω => abs_le.mp (hbound (shots i ω))
  have hmem (i : Fin s) (_ : i ∈ (univ : Finset (Fin s))) : MemLp (X i) 2 μ :=
    memLp_of_bounded (he i) (hmeas i).aestronglyMeasurable 2
  have hpair : Set.Pairwise (↑(univ : Finset (Fin s))) fun i j => IndepFun (X i) (X j) μ :=
    fun i _ j _ hij => (hind hij).comp hscore hscore
  have hv (j : Fin s) : variance (X j) μ ≤ C ^ 2 := by
    have h := variance_le_sq_of_bounded (he j) (hmeas j).aemeasurable
    rwa [show (C - -C) / 2 = C by ring] at h
  have havg : estimate = (fun ω => (s : ℝ)⁻¹ * (∑ j, X j) ω) := by
    ext ω
    simp [estimate, X, Finset.sum_apply]
  apply Real.sqrt_le_sqrt
  rw [havg, variance_const_mul, IndepFun.variance_sum hmem hpair]
  calc
    _ ≤ (s : ℝ)⁻¹ ^ 2 * ∑ _ : Fin s, C ^ 2 :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hv j) (sq_nonneg _)
    _ = M / s := by
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      change _ = C ^ 2 / (s : ℝ)
      have hs' : (s : ℝ) ≠ 0 := (Nat.cast_pos.mpr hs).ne'
      field_simp

/-- Counterexample to the necessity claim after (1). A symmetric error rate
1/4 and two equally frequent outcomes give a strictly positive solution.
Two identical outcomes for the same readout instead give a negative entry. -/
public theorem erratum_e001_two_shots :
    let A : Matrix (Fin 2) (Fin 2) ℝ := !![3 / 4, 1 / 4; 1 / 4, 3 / 4]
    let balanced : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    A ∈ colStochastic ℝ (Fin 2) ∧ IsUnit A.det ∧
    A⁻¹ *ᵥ balanced = balanced ∧ (∀ i, 0 < (A⁻¹ *ᵥ balanced) i) ∧
    A⁻¹ *ᵥ ![1, 0] = ![3 / 2, -(1 / 2 : ℝ)] := by
  intro A balanced
  have hd : A.det = 1 / 2 := by norm_num [A, Matrix.det_fin_two_of]
  have hi : IsUnit A.det := by rw [hd, isUnit_iff_ne_zero]; norm_num
  have he (x y : Fin 2 → ℝ) (hxy : A *ᵥ y = x) : A⁻¹ *ᵥ x = y := by
    rw [← hxy, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul A hi, Matrix.one_mulVec]
  have hbal : A⁻¹ *ᵥ balanced = balanced := by
    apply he
    ext i
    fin_cases i <;> norm_num [balanced, A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  refine ⟨?_, hi, hbal, ?_, ?_⟩
  · rw [mem_colStochastic_iff_sum]
    constructor
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [A]
    · intro j
      fin_cases j <;> norm_num [A, Fin.sum_univ_two]
  · rw [hbal]
    intro i
    fin_cases i <;> norm_num [balanced]
  · apply he
    ext i
    fin_cases i <;> norm_num [A, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

end QatlibQuantumMeasurement.Papers.ScalReadout21
