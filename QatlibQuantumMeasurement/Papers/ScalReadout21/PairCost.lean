module

public import QatlibQuantumMeasurement.Papers.ScalReadout21.PairCalibration
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# Evaluation cost of Eq. (B1), Appendix B of arXiv:2108.12518v1

For a fixed pair of strings the product of the nonzero local probabilities
and the number of zero factors can be shared by all pairs. This gives one
linear pass and a bounded amount of arithmetic per pair. It also covers
perfectly calibrated transitions, for which division by a local probability
would otherwise be undefined.
-/

open Matrix Finset

namespace QatlibQuantumMeasurement.Papers.ScalReadout21

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private noncomputable def weight (a : ℝ) : ℝ := if a = 0 then 1 else a
private noncomputable def zeros (a : ℝ) : ℕ := if a = 0 then 1 else 0

private lemma weight_ne_zero (x : ℝ) : weight x ≠ 0 := by
  by_cases h : x = 0 <;> simp [weight, h]

omit [Fintype ι] [DecidableEq ι] in
private lemma recover (x : ι → ℝ) (s : Finset ι) :
    (∏ k ∈ s, x k) =
      if ∑ k ∈ s, zeros (x k) = 0 then ∏ k ∈ s, weight (x k) else 0 := by
  classical
  by_cases h : ∃ k ∈ s, x k = 0
  · obtain ⟨k, hk, hz⟩ := h
    have hsum := single_le_sum (f := fun j => zeros (x j)) (fun _ _ => Nat.zero_le _) hk
    rw [hz, show zeros 0 = 1 by simp [zeros]] at hsum
    rw [ite_eq_right (Nat.ne_of_gt hsum), prod_eq_zero hk hz]
  · push Not at h
    have he : (∑ k ∈ s, zeros (x k)) = 0 :=
      sum_eq_zero fun k hk => by simp [zeros, h k hk]
    rw [ite_eq_left he]
    exact prod_congr rfl fun k hk => by simp [weight, h k hk]

/-- The shared statistics require one pass over n sites. For each of at most
n² pairs, the summand needs a single two-site lookup and a bounded number
of scalar operations independent of n. The formula has no positivity premise. -/
public theorem pair_evaluation_cost (A : ι → Matrix Bool Bool ℝ)
    (C : (ι × ι) → Matrix (Bool × Bool) (Bool × Bool) ℝ)
    (pairs : Finset (ι × ι)) (hd : ∀ e ∈ pairs, e.1 ≠ e.2) (x y : ι → Bool) :
    let a := fun k => A k (x k) (y k)
    let P := ∏ k, if a k = 0 then 1 else a k
    let Z := ∑ k, if a k = 0 then (1 : ℕ) else 0
    pairs.card ≤ Fintype.card ι ^ 2 ∧
    ((pairs.card : ℝ)⁻¹ • ∑ e ∈ pairs, pairAssignment A (C e) e.1 e.2) x y =
      (pairs.card : ℝ)⁻¹ * ∑ e ∈ pairs,
        C e (x e.1, x e.2) (y e.1, y e.2) *
          (if Z = (if a e.1 = 0 then 1 else 0) + (if a e.2 = 0 then 1 else 0) then
            P / ((if a e.1 = 0 then 1 else a e.1) * (if a e.2 = 0 then 1 else a e.2))
          else 0) := by
  intro a P Z
  refine ⟨by simpa [pow_two] using card_le_univ pairs, ?_⟩
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.sum_apply]
  congr 1
  apply sum_congr rfl
  intro e he
  let i := e.1
  let j := e.2
  let s := ((univ : Finset ι).erase i).erase j
  have hj : j ∈ (univ : Finset ι).erase i := mem_erase.mpr ⟨(hd e he).symm, mem_univ j⟩
  have hp : P = (∏ k ∈ s, weight (a k)) * weight (a j) * weight (a i) := by
    change (∏ k, weight (a k)) = _
    rw [← prod_erase_mul _ (fun k => weight (a k)) (mem_univ i),
        ← prod_erase_mul _ (fun k => weight (a k)) hj]
  have hz : Z = (∑ k ∈ s, zeros (a k)) + zeros (a j) + zeros (a i) := by
    change (∑ k, zeros (a k)) = _
    rw [← sum_erase_add _ (fun k => zeros (a k)) (mem_univ i),
        ← sum_erase_add _ (fun k => zeros (a k)) hj]
  change _ * (∏ k ∈ s, a k) = _ *
    (if Z = zeros (a i) + zeros (a j) then P / (weight (a i) * weight (a j)) else 0)
  rw [recover a s]
  simp only [show Z = zeros (a i) + zeros (a j) ↔ (∑ k ∈ s, zeros (a k)) = 0 by omega]
  have heq : P / (weight (a i) * weight (a j)) = ∏ k ∈ s, weight (a k) := by
    apply (div_eq_iff (mul_ne_zero (weight_ne_zero _) (weight_ne_zero _))).mpr
    rw [hp]
    ring
  rw [heq]

end QatlibQuantumMeasurement.Papers.ScalReadout21
