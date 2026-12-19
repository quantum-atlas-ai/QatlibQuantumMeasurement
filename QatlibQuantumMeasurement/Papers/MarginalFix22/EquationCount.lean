module

public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.NormNum
import Mathlib.Data.Fintype.BigOperators

/-!
# The compression bounds following Proposition 7

Count scalar slots before removing linear dependencies. A k-party
Pauli coefficient uses k letters, each from a four-letter alphabet.
The fifth-power formulation of the strict exponential gap avoids any
rounding of the exponent 1.4n.
-/

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

/-- Direct marginal tables and the single global operator equation. -/
public theorem slot_counts (n k : ℕ) :
    Fintype.card (↥((Finset.univ : Finset (Fin n)).powersetCard k) × (Fin k → Fin 4)) =
      4^k * n.choose k ∧ Fintype.card (Fin n → Fin 4) = 4^n := by
  simp [Finset.card_powersetCard,mul_comm]

private theorem step (n j : ℕ) (h : j < n/2) :
    4 * n.choose j ≤ (n+3).choose (j+1) := by
  rw [Nat.choose_succ_succ, Nat.choose_succ_succ (n+1) j, Nat.choose_succ_succ n j]
  have h1 := Nat.choose_le_succ_of_lt_half_left h
  have h2 := Nat.choose_le_succ n j
  have h3 := Nat.choose_le_succ (n+1) j
  simp only [Nat.succ_eq_add_one] at h1 h2 h3 ⊢
  change (n+1).choose j ≤ (n+2).choose j at h3
  omega

private theorem growth (j : ℕ) : 4^(j+2) < (3*(j+2)+1).choose (j+2) := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [show 3*(j.succ+2)+1 = (3*(j+2)+1)+3 by omega, Nat.succ_add,pow_succ,mul_comm]
    exact (Nat.mul_lt_mul_of_pos_left ih (by decide : 0 < 4)).trans_le
      (step _ _ (by omega))

/-- For n>5 and .7n<k<.9n the difference is strictly greater
than 2^(7n/5), equivalently its fifth power exceeds 2^(7n). -/
public theorem exponential_gap {n k : ℕ} (hn : 5 < n) (hl : 7*n < 10*k)
    (hu : 10*k < 9*n) : 2^(7*n) < (4^k*n.choose k - 4^n)^5 := by
  have hj : 4^(n-k) < n.choose k := by
    rw [← Nat.choose_symm (by omega : k ≤ n)]
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : n-k ≠ 0) with ⟨j,hj⟩
    rw [hj]
    cases j with
    | zero => simp; omega
    | succ j => exact (growth j).trans_le (Nat.choose_le_choose _ (by omega))
  have he : 4^k ≤ 4^k*n.choose k - 4^n := by
    have hs := Nat.mul_le_mul_left (4^k) (show 4^(n-k)+1 ≤ n.choose k from hj)
    rw [Nat.mul_add,← pow_add,show k+(n-k) = n by omega,mul_one] at hs
    omega
  calc
    _ < (4^k)^5 := by
      rw [show 4 = 2^2 by rfl,← pow_mul,← pow_mul]
      exact Nat.pow_lt_pow_right (by decide) (by omega)
    _ ≤ _ := Nat.pow_le_pow_left he _

/-- Below half the sites the direct system has fewer scalar slots. -/
public theorem no_saving {n k : ℕ} (h : 2*k < n) : 4^k*n.choose k < 4^n := by
  calc
    _ ≤ 4^k * 2^n := Nat.mul_le_mul_left _ (Nat.choose_le_two_pow n k)
    _ < _ := by
      rw [show 4 = 2^2 by rfl,← pow_mul,← pow_mul,← pow_add]
      exact Nat.pow_lt_pow_right (by decide) (by omega)

end QatlibQuantumMeasurement.Papers.MarginalFix22
