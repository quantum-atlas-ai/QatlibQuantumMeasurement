module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.SymmetricMoments
public import QatlibQuantumMeasurement.Papers.AdaptCompQST18.Support
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Mean fidelity in Eqs. (8)–(9)

Write each POVM effect in the occupation basis aligned with its pure
guess. The Haar score in those coordinates has entries proportional to
the occupation of mode zero plus one. The equality case fixes both the
diagonal and the off-diagonal entries of every effect.
-/

open Matrix
open scoped ComplexOrder
open QatlibQuantumMeasurement.Papers.AdaptCompQST18 (support_reduction_eqA2)

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

variable {K J : Type*} [Fintype K] [Fintype J]

/-- The mean score is bounded by (m+1)/(m+d). Equality forces every
positive effect to be supported on the all-in-mode-zero ray in the
corresponding guess frame. The occupation diagonal of Eq. (9) and the
total trace of the effects are inputs. -/
public theorem mean_optimal_effects (m d : ℕ) (hd : 0 < d)
    (occ : K → ℕ) (k : K) (hle : ∀ i, occ i ≤ m) (hmax : ∀ i, occ i = m ↔ i = k)
    (E : J → Matrix K K ℂ) (he : ∀ j, (E j).PosSemidef)
    (ht : ∑ j, ∑ i, (E j i i).re = copyDim m d)
    (score : ℝ)
    (hs : score = (∑ j, ∑ i, (E j i i).re * (occ i + 1:ℝ)) /
      (((m:ℝ)+1)*copyDim (m+1) d)) :
    score ≤ (m+1:ℝ)/(m+d) ∧ (score = (m+1:ℝ)/(m+d) ↔
      ∀ j a b, a ≠ k ∨ b ≠ k → E j a b = 0) := by
  classical
  have hn (j : J) (i : K) : 0 ≤ (E j i i).re := (he j).diag_nonneg.1
  have hn' (j : J) (i : K) : 0 ≤ (E j i i).re * ((m:ℝ)-occ i) :=
    mul_nonneg (hn j i) (sub_nonneg.mpr (by exact_mod_cast hle i))
  let gap := ∑ j, ∑ i, (E j i i).re * ((m:ℝ)-occ i)
  have hgap : 0 ≤ gap := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => hn' j i
  have hd' : 0 < copyDim (m+1) d := by
    unfold copyDim
    exact_mod_cast Nat.choose_pos (by omega)
  have hid : ((m+1:ℝ)/(m+d)-score) * (((m:ℝ)+1)*copyDim (m+1) d) = gap := by
    rw [← copy_ratio m d hd, hs, sub_mul, div_mul_cancel₀ _ (by positivity),
      show copyDim m d * (copyDim (m+1) d)⁻¹ * (((m:ℝ)+1)*copyDim (m+1) d) =
        copyDim m d * ((m:ℝ)+1) by field_simp, ← ht]
    unfold gap
    simp only [Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    ring
  have hpos : 0 < ((m:ℝ)+1)*copyDim (m+1) d := by positivity
  refine ⟨sub_nonneg.mp (nonneg_of_mul_nonneg_left (hgap.trans hid.ge) hpos), ?_⟩
  constructor
  · intro h
    have hzero : gap = 0 := by rw [← hid, h, sub_self, zero_mul]
    have annih (j : J) (a : K) (ha : a ≠ k) : E j a a = 0 := by
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
        Finset.sum_nonneg fun i _ => hn' j i)).mp hzero j (Finset.mem_univ _)
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => hn' j i)).mp hj a
        (Finset.mem_univ _)
      have hp : (occ a:ℝ) < m := by
        exact_mod_cast lt_of_le_of_ne (hle a) (mt (hmax a).mp ha)
      have hz := (mul_eq_zero.mp hi).resolve_right (sub_pos.mpr hp).ne'
      exact Complex.ext hz (he j).diag_nonneg.2.symm
    intro j a b hab
    rcases hab with ha | hb
    · exact (support_reduction_eqA2 (he j) (annih j a ha) b).2
    · exact (support_reduction_eqA2 (he j) (annih j b hb) a).1
  · intro h
    have hz : gap = 0 := by
      refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
      by_cases hi : i = k
      · simp [(hmax i).mpr hi]
      · simp [h j i i (.inl hi)]
    exact (sub_eq_zero.mp ((mul_eq_zero.mp (hid.trans hz)).resolve_right hpos.ne')).symm

end QatlibQuantumMeasurement.Papers.ChannelFree17
