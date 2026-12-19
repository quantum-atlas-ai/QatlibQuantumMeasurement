module

public import QatlibQuantumMeasurement.Papers.AdaptCompQST18.Support
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Equality in Eq. (18)

Take the quantization axis along the mean spin. In that frame
the parallel component is nonnegative and the orthogonal ones
are zero. Level k has magnetic number J−k.
-/

open Matrix
open scoped ComplexOrder
open QatlibQuantumMeasurement.Papers.AdaptCompQST18 (pure_eigenbasis_unique)

namespace QatlibQuantumMeasurement.Papers.OptSeqWeak18

/-- For a positive trace-normalized effect in the mean-spin frame,
coherency is bounded by one, with equality precisely at the pole. -/
public theorem coherent_pole_eq18 (N : ℕ) (hn : 0 < N)
    (E : Matrix (Fin (N+1)) (Fin (N+1)) ℂ) (he : E.PosSemidef) (ht : E.trace = 1)
    (hdir : 0 ≤ ∑ i : Fin (N+1), ((N:ℝ)/2-i.val) * (E i i).re) :
    let C := ((∑ i : Fin (N+1), ((N:ℝ)/2-i.val) * (E i i).re) / ((N:ℝ)/2))^2
    C ≤ 1 ∧ (C = 1 ↔ E = Matrix.single 0 0 1) := by
  intro C
  let m := ∑ i : Fin (N+1), (i.val:ℝ) * (E i i).re
  have hm : 0 ≤ m := Finset.sum_nonneg fun _ _ => mul_nonneg (Nat.cast_nonneg _) he.diag_nonneg.1
  have hp : 0 < (N:ℝ)/2 := by positivity
  have heq : (∑ i : Fin (N+1), ((N:ℝ)/2-i.val) * (E i i).re) = (N:ℝ)/2 - m := by
    simp only [sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,← Complex.re_sum]
    change (N:ℝ)/2 * E.trace.re - m = _
    rw [ht,Complex.one_re,mul_one]
  rw [heq] at hdir
  unfold C
  rw [heq]
  have hle := (div_le_one hp).mpr (show (N:ℝ)/2-m ≤ (N:ℝ)/2 by linarith)
  have hnn := div_nonneg hdir hp.le
  refine ⟨pow_le_one₀ hnn hle, ?_⟩
  constructor
  · intro h
    have hm0 : m = 0 := by
      have hh : ((N:ℝ)/2-m)/((N:ℝ)/2) = 1 := by nlinarith
      rw [div_eq_iff hp.ne'] at hh
      linarith
    have off (i : Fin (N+1)) (hi : i ≠ 0) : E i i = 0 := by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg
        (fun i _ => mul_nonneg (Nat.cast_nonneg (i.val))
          (show 0 ≤ (E i i).re from he.diag_nonneg.1))).mp hm0 i (Finset.mem_univ _)
      have hin : (i.val:ℝ) ≠ 0 := by exact_mod_cast (show i.val ≠ 0 from fun hh => hi (Fin.ext hh))
      exact Complex.ext ((mul_eq_zero.mp hzero).resolve_left hin) he.diag_nonneg.2.symm
    apply pure_eigenbasis_unique 0 he
    intro i
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl, ← ht]
      symm
      exact Finset.sum_eq_single 0 (fun j _ hj => off j hj) (by simp)
    · rw [ite_eq_right hi, off i hi]
  · intro h
    have hm0 : m = 0 := by
      apply Finset.sum_eq_zero
      intro i _
      by_cases hi : i = 0
      · simp [hi]
      · simp [h,Matrix.single,Ne.symm hi]
    rw [hm0,sub_zero,div_self hp.ne',one_pow]

end QatlibQuantumMeasurement.Papers.OptSeqWeak18
