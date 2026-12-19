module

public import QatlibQuantumMeasurement.Concepts.AssignmentMatrix
public import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Subspace reduction for scalable readout mitigation

Sections II–III, Eqs. (5)–(6) and note [38] of arXiv:2108.12518v1.
Distinct observed bit strings index both axes of the reduced system. All
normalization assumptions are explicit.
-/

open Finset Matrix QatlibQuantumMeasurement.Concepts.AssignmentMatrix

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ScalReadout21

variable {n : ℕ} {K : Type*} [Fintype K]

/-- Number of distinct observed rows, bounded by both the shot count and
the dimension of the full bit-string space (§II). -/
theorem observed_dimension {s : ℕ} (shots : Fin s → (Fin n → Bool)) :
    (univ.image shots).card ≤ min s (2 ^ n) := by
  apply le_min
  · simpa using (card_image_le (s := univ) (f := shots))
  · simpa [Fintype.card_fun] using card_le_univ (univ.image shots)

/-- The entry selected by the Hamming cutoff in Eq. (5), before normalization. -/
noncomputable def retained (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (label : K ↪ (Fin n → Bool)) (D : ℕ) (i j : K) : ℝ :=
  if #{k | label i k ≠ label j k} ≤ D then A (label i) (label j) else 0

/-- Equation (5), with an independent normalizer for each retained column. -/
noncomputable def reduced (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (label : K ↪ (Fin n → Bool)) (D : ℕ) : Matrix K K ℝ :=
  Matrix.of fun i j => retained A label D i j / ∑ k, retained A label D k j

/-- A missing ideal bit string has zero reconstructed weight for any vector
on the selected support, including an exact solution without truncation. -/
theorem missing_bitstring (label : K ↪ (Fin n → Bool)) (x : K → ℝ)
    (ideal : (Fin n → Bool) → ℝ) (b : Fin n → Bool) (hb : b ∉ Set.range label)
    (hn : ideal b ≠ 0) :
    (∑ i, if label i = b then x i else 0) = 0 ∧
    (fun y => ∑ i, if label i = y then x i else 0) ≠ ideal := by
  have h : (∑ i, if label i = b then x i else 0) = 0 :=
    Finset.sum_eq_zero fun i _ => ite_eq_right (fun he => hb ⟨i, he⟩)
  exact ⟨h, fun he => hn ((congrFun he b).symm.trans h)⟩

variable [DecidableEq K]

/-- Eq. (5) restores column stochasticity whenever the surviving sums are
positive. Positive diagonal entries suffice for every Hamming cutoff. -/
theorem reduced_stochastic_eq5 (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (ha : A ∈ colStochastic ℝ (Fin n → Bool)) (label : K ↪ (Fin n → Bool)) (D : ℕ) :
    ((∀ j, 0 < A (label j) (label j)) → ∀ j, 0 < ∑ k, retained A label D k j) ∧
    ((∀ j, 0 < ∑ k, retained A label D k j) → reduced A label D ∈ colStochastic ℝ K) := by
  have h (i j : K) : 0 ≤ retained A label D i j := by
    unfold retained
    split
    · exact nonneg_of_mem_colStochastic ha
    · exact le_rfl
  constructor
  · intro hdiag j
    have hdiag' : 0 < retained A label D j j := by simpa [retained] using hdiag j
    exact hdiag'.trans_le (single_le_sum (f := fun k => retained A label D k j)
      (fun k _ => h k j) (mem_univ j))
  · intro hs
    rw [mem_colStochastic_iff_sum]
    refine ⟨fun i j => div_nonneg (h i j) (hs j).le, fun j => ?_⟩
    simp only [reduced, of_apply, ← Finset.sum_div]
    exact div_self (hs j).ne'

/-- At zero cutoff only the diagonal survives. At cutoff n every selected
entry survives, as stated in note [38]. -/
theorem cutoff_endpoints (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (label : K ↪ (Fin n → Bool)) (hdiag : ∀ j, A (label j) (label j) ≠ 0) :
    reduced A label 0 = 1 ∧ ∀ i j, retained A label n i j = A (label i) (label j) := by
  have hzero (i j : K) : retained A label 0 i j =
      if i = j then A (label j) (label j) else 0 := by
    by_cases h : i = j
    · subst i
      simp [retained]
    · have hne := label.injective.ne h
      obtain ⟨k, hk⟩ := Function.ne_iff.mp hne
      have hpos : 0 < #{k | label i k ≠ label j k} :=
        card_pos.mpr ⟨k, mem_filter.mpr ⟨mem_univ k, hk⟩⟩
      simp [retained, h, not_le.mpr hpos]
  constructor
  · ext i j
    by_cases h : i = j <;> simp [reduced, hzero, Matrix.one_apply, h, hdiag]
  · intro i j
    have hcard : #{k | label i k ≠ label j k} ≤ n := by
      simpa using card_le_univ (univ.filter fun k => label i k ≠ label j k)
    simp [retained, hcard]

/-- Eq. (6). Left Jacobi scaling is equivalent to the original solve for
nonzero diagonal. The second equality evaluates the preconditioned product
row by row using only entries selected in Eq. (5). -/
theorem jacobi_equivalence_eq6 (A : Matrix (Fin n → Bool) (Fin n → Bool) ℝ)
    (label : K ↪ (Fin n → Bool)) (D : ℕ) (x y : K → ℝ) :
    let B := reduced A label D
    let P := diagonal fun i => (B i i)⁻¹
    (∀ i, B i i ≠ 0) →
    ((P * B) *ᵥ x = P *ᵥ y ↔ B *ᵥ x = y) ∧
      (∀ i, ((P * B) *ᵥ x) i = (B i i)⁻¹ *
        ∑ j, (retained A label D i j / ∑ k, retained A label D k j) * x j) := by
  intro B P h
  rw [← Matrix.mulVec_mulVec]
  constructor
  · refine ⟨fun he => ?_, fun he => by rw [he]⟩
    ext i
    have hi := congrFun he i
    simp only [P, Matrix.mulVec_diagonal] at hi
    exact mul_left_cancel₀ (inv_ne_zero (h i)) hi
  · intro i
    rw [show P = diagonal (fun i => (B i i)⁻¹) from rfl, Matrix.mulVec_diagonal]
    rfl

end QatlibQuantumMeasurement.Papers.ScalReadout21
