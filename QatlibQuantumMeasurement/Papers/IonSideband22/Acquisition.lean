module

public import QatlibQuantumMeasurement.Papers.IonSideband22.PhaseGrid
import Mathlib.Tactic.GCongr

/-!
# Number of phase settings and population parameters

The two cutoffs in the Outlook of arXiv:2205.11444v1 refer to different
states. The undisturbed input occupies levels zero through n. At each
phase the displaced population fit uses levels zero through k. The
comparison of total counts requires control of k relative to n.
-/

namespace QatlibQuantumMeasurement.Papers.IonSideband22

/-- Exact size of the phase grid in (5), the per-setting population
array, and the underlying input matrix. -/
public theorem acquisition_counts (d n k : ℕ) :
    Fintype.card (PhaseGrid d n) = (2*n+2)^d ∧
    Fintype.card (Occupation d k) = (k+1)^d ∧
    Fintype.card (Occupation d n × Occupation d n) = (n+1)^(2*d) := by
  simp only [PhaseGrid, Occupation, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin,
    ZMod.card, Nat.mul_add, Nat.mul_one, two_mul d, pow_add, and_self]

/-- Explicit constants for the O(kᵈ) fixed-mode fit in the Outlook. -/
public theorem population_count_bound (d k : ℕ) (hk : 1 ≤ k) :
    k^d ≤ Fintype.card (Occupation d k) ∧
    Fintype.card (Occupation d k) ≤ 2^d * k^d := by
  rw [(acquisition_counts d 0 k).2.1, ← mul_pow]
  exact ⟨Nat.pow_le_pow_left (by omega) _, Nat.pow_le_pow_left (by omega) _⟩

/-- At fixed mode count and comparable cutoffs, the full table and the
input matrix have the same order. No statistical accuracy is inferred. -/
public theorem table_size_comparison (d n k L : ℕ) (hn : n ≤ k) (hk : k+1 ≤ L*(n+1)) :
    let D := Fintype.card (Occupation d n × Occupation d n)
    let T := Fintype.card (PhaseGrid d n × Occupation d k)
    2^d * D ≤ T ∧ T ≤ (2*L)^d * D := by
  intro D T
  obtain ⟨a,b,c⟩ := acquisition_counts d n k
  unfold D T
  rw [Fintype.card_prod (α := PhaseGrid d n), a,b,c, two_mul d, pow_add,
    show 2*n+2 = 2*(n+1) by omega, mul_pow, mul_pow]
  constructor
  · rw [← mul_assoc]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)
  · have he := Nat.mul_le_mul_left (2^d * (n+1)^d) (Nat.pow_le_pow_left hk d)
    rw [mul_pow] at he
    exact he.trans_eq (by ring)

end QatlibQuantumMeasurement.Papers.IonSideband22
