module

public import QatlibQuantumMeasurement.Papers.SelfTelep07.SelfTeleportation
public import QatlibQuantumMeasurement.Papers.Toth10.FidelityAndWitnesses
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FinCases

/-!
# The accepted Schur sectors for two-level systems

For the partition (n−k,k), (11) gives dimension n−2k+1. By (12) the
multiplicity is one when k=0, and for k>0 the ratio of multiplicity to
dimension is binom(n,k−1)/k. Thus precisely the symmetric sector is
rejected. In Schmidt coordinates its weight can be computed directly
using the Dicke projectors.
-/

open Matrix Finset QatlibQuantumMeasurement.Papers.Toth10

namespace QatlibQuantumMeasurement.Papers.SelfTelep07

/-- The two-row dimensions in Eqs. (11) and (12), with the multiplicity
written as the difference of successive binomial coefficients. -/
public def qubitMultiplicity (n k : ℕ) : ℕ :=
  n.choose k - if k = 0 then 0 else n.choose (k-1)

/-- With n positive the test defining Aₙ accepts all two-row sectors except
(n,0). This includes the endpoint of equal dimensions. -/
public theorem qubit_accepted_sectors {n k : ℕ} (hn : 0 < n) (hk : 2*k ≤ n) :
    n - 2*k + 1 ≤ qubitMultiplicity n k ↔ k ≠ 0 := by
  cases k with
  | zero => simp [qubitMultiplicity, hn.ne']
  | succ l =>
    have hlo : l+1 ≤ n.choose l := by
      rw [← Nat.choose_succ_self_right l]
      exact Nat.choose_le_choose l (by omega)
    have hmul : (n.choose (l+1) - n.choose l) * (l+1) =
        n.choose l * (n - 2*(l+1) + 1) := by
      rw [Nat.sub_mul, Nat.choose_succ_right_eq, ← Nat.mul_sub,
        show n-l-(l+1) = n-2*(l+1)+1 by omega]
    have hle := Nat.mul_le_mul_right (n - 2*(l+1) + 1) hlo
    rw [← hmul, Nat.mul_comm (l+1)] at hle
    simpa [qubitMultiplicity] using Nat.le_of_mul_le_mul_right hle (by omega)

private lemma weight_count (n k : ℕ) :
    #{x : QubitBasis n | hammingWeight x = k} = n.choose k := by
  calc
    _ = (powersetCard k (univ : Finset (Fin n))).card := by
      refine card_bij (fun x _ => univ.filter fun i => x i = 1) ?_ ?_ ?_
      · intro x hx
        exact mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hx).2⟩
      · intro x _ y _ h
        funext i
        have hh := Finset.ext_iff.mp h i
        simp only [mem_filter, mem_univ, true_and] at hh
        omega
      · intro s hs
        let x : QubitBasis n := fun i => if i ∈ s then 1 else 0
        have he : univ.filter (fun i => x i = 1) = s := by
          ext i
          by_cases hi : i ∈ s <;> simp [x, hi]
        refine ⟨x, mem_filter.mpr ⟨mem_univ _, ?_⟩, he⟩
        rw [hammingWeight, he, (mem_powersetCard.mp hs).2]
    _ = _ := by simp

/-- Reduced n-copy state, in the eigenbasis of the single-copy reduced state. -/
public noncomputable def schmidtTensor (n : ℕ) (p q : ℝ) :
    Matrix (QubitBasis n) (QubitBasis n) ℂ :=
  diagonal fun x => ((p ^ (n - hammingWeight x) * q ^ hammingWeight x : ℝ) : ℂ)

private lemma dicke_trace (n : ℕ) (p q : ℝ) (k : Fin (n+1)) :
    (dickeProj n k.val * schmidtTensor n p q).trace = (↑(p^(n-k.val) * q^k.val) : ℂ) := by
  let W := ((p^(n-k.val) * q^k.val : ℝ) : ℂ)
  have ht (x : QubitBasis n) :
      (dickeProj n k.val * schmidtTensor n p q) x x =
        if hammingWeight x = k.val then (n.choose k.val : ℂ)⁻¹ * W else 0 := by
    rw [schmidtTensor, Matrix.mul_diagonal, dickeProj, Matrix.of_apply, dickeVec]
    by_cases hx : hammingWeight x = k.val
    · simp only [hx, ↓reduceIte, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
        ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg _), W]
      push_cast
      rfl
    · simp [hx]
  simp only [Matrix.trace, Matrix.diag_apply, ht]
  rw [← sum_filter, sum_const, weight_count, nsmul_eq_mul, ← mul_assoc,
    mul_inv_cancel₀ (by exact_mod_cast (Nat.choose_pos (show k.val ≤ n by omega)).ne'), one_mul]

/-- The two-level specialization of the estimate after Eq. (2). In the
Schmidt basis the probability of discarding the symmetric sector is the
displayed sum. Bounding its n+1 terms gives the paper's d=2 lower bound
on acceptance. -/
public theorem qubit_success_after_eq2 (n : ℕ) (hn : 0 < n) (p q : ℝ)
    (hq : 0 ≤ q) (hpq : q ≤ p) (hs : p + q = 1) :
    let failure := (symSubspaceProj n * schmidtTensor n p q).trace.re
    (∀ k, 2*k ≤ n → (n - 2*k + 1 ≤ qubitMultiplicity n k ↔ k ≠ 0)) ∧
    failure = ∑ k : Fin (n+1), p^(n-k.val) * q^k.val ∧
    failure ≤ ((n : ℝ) + 1) * p^n ∧
    1 - 2 * ((n : ℝ) + 1)^3 * p^n ≤ 1 - failure ∧
    (q = 0 → 1 - failure = 0) := by
  intro failure
  have hf : failure = ∑ k : Fin (n+1), p^(n-k.val) * q^k.val := by
    simp only [failure, symSubspaceProj, Finset.sum_mul, Matrix.trace_sum, dicke_trace,
      Complex.re_sum, Complex.ofReal_re]
  have hp := hq.trans hpq
  have ht : failure ≤ ((n : ℝ)+1) * p^n := by
    rw [hf]
    calc
      _ ≤ ∑ _ : Fin (n+1), p^n := sum_le_sum fun k _ => by
        calc
          _ ≤ p^(n-k.val) * p^k.val :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hq hpq _) (pow_nonneg hp _)
          _ = _ := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      _ = _ := by simp
  refine ⟨fun _ hk => qubit_accepted_sectors hn hk, hf, ht, ?_, ?_⟩
  · have hc : (n : ℝ) + 1 ≤ 2 * ((n : ℝ)+1)^3 := by
      have hpow : (n : ℝ) + 1 ≤ ((n : ℝ)+1)^3 :=
        le_self_pow₀ (by simp) (by decide)
      linarith
    exact sub_le_sub_left (ht.trans (mul_le_mul_of_nonneg_right hc (pow_nonneg hp n))) _
  · intro hz
    have h1 : p = 1 := by linarith
    rw [hf, sum_eq_single 0]
    · simp [h1]
    · intro k _ hk
      have hne : k.val ≠ 0 := fun h => hk (Fin.ext h)
      rw [hz, zero_pow hne, mul_zero]
    · simp

end QatlibQuantumMeasurement.Papers.SelfTelep07
