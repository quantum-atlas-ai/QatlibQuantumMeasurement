module

public import QatlibQuantumMeasurement.Papers.FastSimple19.MutualReadout
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Example A, Eqs. (13)–(14)

The projectors of any complete family of mutually unbiased bases obey
the two-copy identity. The ensemble weights and the weights of the
measurement effects differ by a factor of d.
-/

open Matrix
open scoped Kronecker
open QatlibQuantumMeasurement.Papers.FastSimple19

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

private theorem measure_sum {E : Fin (d+1) → Fin d → M} (he : Mutual E)
    (hd : 0 < d) (X : M) :
    ∑ a, ∑ i, (X * E a i).trace • E a i = X + X.trace • (1:M) := by
  apply mutual_complete he hd
  intro b j
  have dn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have block (a : Fin (d+1)) :
      ∑ i, (X * E a i).trace * (E a i * E b j).trace =
        if a = b then (X * E b j).trace else X.trace * (d:ℂ)⁻¹ := by
    by_cases h : a = b
    · subst a
      simp [(he.basis b).overlap]
    · simp only [ite_eq_right h, he.cross a b h]
      rw [← Finset.sum_mul, ← trace_sum, ← Matrix.mul_sum, (he.basis a).resolution, Matrix.mul_one]
  rw [Matrix.add_mul, trace_add, Matrix.smul_mul, Matrix.one_mul, trace_smul, (he.basis b).unitTrace]
  simp only [Matrix.sum_mul, trace_sum, Matrix.smul_mul, trace_smul, smul_eq_mul, block, mul_one]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sum_congr (s₁ := Finset.univ.erase b) (s₂ := Finset.univ.erase b) rfl
    (g := fun _ => X.trace * (d:ℂ)⁻¹) (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)]
  simp [Finset.card_erase_of_mem]
  field_simp

/-- Unnormalized Eq. (13). The right side is twice the two-site
symmetric projector, whose trace is d(d+1). -/
public theorem complete_bases_two_copy {E : Fin (d+1) → Fin d → M}
    (he : Mutual E) (hd : 0 < d) :
    ∑ a, ∑ i, E a i ⊗ₖ E a i = 1 +
      (Matrix.of fun r s : Fin d × Fin d => if r = s.swap then (1:ℂ) else 0) := by
  ext ⟨i,j⟩ ⟨k,l⟩
  have h := congrArg (fun Z : M => Z j l) (measure_sum he hd (Matrix.single k i 1))
  have ht : (Matrix.single k i (1:ℂ)).trace = if i = k then 1 else 0 := by
    by_cases e : i = k
    · subst k; simp
    · simp [e, Matrix.trace_single_eq_of_ne _ _ _ (Ne.symm e)]
  simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.trace_single_mul, smul_eq_mul,
    one_mul, Matrix.add_apply, ht] at h
  simp only [Matrix.sum_apply, kroneckerMap_apply, Matrix.add_apply]
  rw [h]
  simp [Matrix.one_apply, Matrix.single, ite_and, mul_ite, eq_comm, add_comm]
  split_ifs <;> rfl

/-- With the POVM weights the matched one-receiver state is the
right hand side of (14) for trace-one input. -/
public theorem complete_bases_receiver {E : Fin (d+1) → Fin d → M}
    (he : Mutual E) (hd : 0 < d) (ρ : M) (ht : ρ.trace = 1) :
    ((d:ℂ)+1)⁻¹ • (∑ a, ∑ i, (ρ * E a i).trace • E a i) =
      ((d:ℂ)+1)⁻¹ • ρ + ((d:ℂ)+1)⁻¹ • (1:M) := by
  rw [measure_sum he hd, ht, one_smul, smul_add]

/-- With the printed weights the trace in (14) is instead 1/d. -/
public theorem eq14_trace {E : Fin (d+1) → Fin d → M}
    (he : Mutual E) (hd : 0 < d) (ρ : M) (ht : ρ.trace = 1) :
    (((d:ℂ)*(d+1))⁻¹ • (∑ a, ∑ i, (ρ * E a i).trace • E a i)).trace = (d:ℂ)⁻¹ := by
  rw [measure_sum he hd, ht, one_smul, trace_smul, trace_add, ht, trace_one, Fintype.card_fin,
    smul_eq_mul]
  have hn : (d:ℂ) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero d
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.ChannelFree17
