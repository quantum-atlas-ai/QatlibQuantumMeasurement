module

public import QatlibQuantumMeasurement.Papers.FiveBasesPure14.Interleaved
import Mathlib.Tactic.FinCases

/-!
# Independent checks of the printed claims in arXiv:1411.2789v1

The failure of the prefactor in Eq. (5), the ambiguity with no zeros
and the missing support condition in the purity test are distinct issues.
No counterexample below applies to the adaptive five-basis protocol.
-/

namespace QatlibQuantumMeasurement.Papers.FiveBasesPure14

open Matrix Complex QatlibQuantumMeasurement.Concepts.Coherence
open scoped ComplexOrder

/-- Even with real amplitudes, the factor in Eq. (5) is incompatible
with normalized Born probabilities. All four coordinates are occupied. -/
public theorem eq5_scale_fails :
    ∃ c : Fin 4 → ℂ, tr (pureStateMatrix c) = 1 ∧
      Lambda 4 (readout (pureStateMatrix c) 0 1 1).re
        (readout (pureStateMatrix c) 0 1 (-1)).re
        (readout (pureStateMatrix c) 0 1 I).re
        (readout (pureStateMatrix c) 0 1 (-I)).re ≠ 2 * c 0 * star (c 1) := by
  refine ⟨fun _ => 1/2, by norm_num [pureStateMatrix,tr,Fin.sum_univ_succ], ?_⟩
  rw [readout_eq _ _ _ (z := 1) (by simp), readout_eq _ _ _ (z := -1) (by simp),
    readout_eq _ _ _ (z := I) (by simp), readout_eq _ _ _ (z := -I) (by simp)]
  intro e
  have h := congrArg Complex.re e
  norm_num [Lambda,pureStateMatrix, div_eq_mul_inv, Complex.mul_re, Complex.mul_im] at h
  have hh := congrArg (fun x : ℝ => x ^ 2) h
  norm_num [mul_pow,Real.sq_sqrt] at hh

private def alt (a b : ℂ) (i : Fin 4) : ℂ := if i.val % 2 = 0 then a else b

private theorem switched (a b : ℂ) (ha : star a = a) (hb : star b = b) :
    SameFour (pureStateMatrix (alt a b)) (pureStateMatrix (alt b a)) := by
  have e (i j : Fin 4) (h : i.val % 2 ≠ j.val % 2) (z : ℂ) (hz : star z * z = 1) :
      readout (pureStateMatrix (alt a b)) i j z =
      readout (pureStateMatrix (alt b a)) i j z := by
    rw [readout_eq _ _ _ hz, readout_eq _ _ _ hz]
    simp only [pureStateMatrix, alt]
    split_ifs <;> first | omega | (simp only [ha,hb]; ring)
  intro s z hz i
  have hu : star z * z = 1 := by rcases hz with rfl|hz <;> simp_all only
    [Set.mem_singleton_iff,star_one,mul_one,star_def,conj_I,neg_mul,I_mul_I,neg_neg]
  have hp : ∀ (t : Fin 2) (k : Fin 4), k.val % 2 ≠ (partner t k).val % 2 := by decide
  have hn : partner s i ≠ i := fun h => hp s i (by rw [h])
  unfold basisVector
  rw [ite_eq_right hn]
  split
  · exact e _ _ (hp s i) z hu
  · exact e _ _ (hp s i).symm (-z) (by rw [star_neg,neg_mul_neg,hu])

/-- Two normalized, everywhere nonzero states with distinct populations
agree on *all outcomes* of the four bases, including the closing edge. -/
public theorem full_support_ambiguity :
    ∃ c d : Fin 4 → ℂ, tr (pureStateMatrix c) = 1 ∧ tr (pureStateMatrix d) = 1 ∧
      (∀ i, c i ≠ 0 ∧ d i ≠ 0) ∧ pureStateMatrix c 0 0 ≠ pureStateMatrix d 0 0 ∧
      SameFour (pureStateMatrix c) (pureStateMatrix d) := by
  refine ⟨alt (1/10) (7/10),alt (7/10) (1/10),?_,?_,?_,?_,switched _ _ (by simp) (by simp)⟩
  · norm_num [tr,pureStateMatrix,alt,Fin.sum_univ_succ]; norm_num [map_ofNat]
  · norm_num [tr,pureStateMatrix,alt,Fin.sum_univ_succ]; norm_num [map_ofNat]
  · intro i; unfold alt; split <;> norm_num
  · norm_num [pureStateMatrix,alt]

/-- The diagonal mixture of labels 0 and 2 passes all nearest-neighbour
tests, even if the closing edge is included. -/
public theorem zero_gap_mixture :
    ∃ A : Matrix (Fin 4) (Fin 4) ℂ, A.PosSemidef ∧ A.trace = 1 ∧
      (∀ i : Fin 4, A (i+1) i * A i (i+1) = A i i * A (i+1) (i+1)) ∧ ¬ Pure A := by
  let p : Fin 4 → ℂ := ![1/2,0,1/2,0]
  refine ⟨diagonal p, PosSemidef.diagonal ?_, ?_, ?_, fun hp => ?_⟩
  · intro i; fin_cases i <;> norm_num [p,Complex.nonneg_iff]
  · norm_num [trace,p,Fin.sum_univ_succ]
  · intro i; fin_cases i <;> norm_num [diagonal_apply,p,Fin.reduceFinMk]
  · have he := hp.saturates 0 2
    norm_num [p,diagonal_apply] at he

end QatlibQuantumMeasurement.Papers.FiveBasesPure14
