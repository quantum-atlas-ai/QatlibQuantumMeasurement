module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Fixed-site contractions, Eqs. (8)–(18)

Fix the physical letter at one site. Its prefix and suffix words
are x and y, and i and j index the two adjacent bonds. The empirical
weights include the indicator for the fixed letter. Summing against
the model gives the two Gram factors. Summing against the histogram
needs only the observed words.
-/

namespace QatlibQuantumMeasurement.Papers.HanGuoWang22

noncomputable section

variable {I J X Y T : Type*} [Fintype I] [Fintype J] [Fintype X] [Fintype Y]
  (L : X → I → ℝ) (R : Y → J → ℝ)

def model (W : I → J → ℝ) (s : X × Y) :=
  ∑ b : I × J, W b.1 b.2 * L s.1 b.1 * R s.2 b.2

def gram (A : X → I → ℝ) (i k : I) := ∑ x, A x i * A x k

def contract (P : X × Y → ℝ) (k : I) (l : J) :=
  ∑ s : X × Y, P s * (L s.1 k * R s.2 l)

/-- Denominator of (15) for an arbitrary center slice. -/
theorem model_contraction (W : I → J → ℝ) (k : I) (l : J) :
    contract L R (model L R W) k l =
      ∑ i, ∑ j, W i j * gram L i k * gram R j l := by
  unfold contract model
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Fintype.sum_prod_type]
  unfold gram
  conv_rhs => lhs; rw [Finset.mul_sum]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

variable [Fintype T] [DecidableEq X] [DecidableEq Y]

def empirical (sample : T → X × Y) (w : T → ℝ) (s : X × Y) :=
  ∑ t, if s = sample t then w t else 0

omit [Fintype I] [Fintype J] in
/-- Numerator of (15), evaluated by the one-hot contractions in (18). -/
theorem sample_contraction (sample : T → X × Y) (w : T → ℝ) (k : I) (l : J) :
    contract L R (empirical sample w) k l =
      ∑ t, w t * (L (sample t).1 k * R (sample t).2 l) := by
  unfold contract empirical
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  simp [ite_mul]

/-- The local multiplicative update agrees with evaluating its
numerator from the records and denominator from the two Gram tables. -/
theorem local_update (sample : T → X × Y) (w : T → ℝ) (W : I → J → ℝ) (k : I) (l : J)
    (_hn : contract L R (model L R W) k l ≠ 0) :
    W k l * (contract L R (empirical sample w) k l / contract L R (model L R W) k l) =
      W k l * ((∑ t, w t * (L (sample t).1 k * R (sample t).2 l)) /
        (∑ i, ∑ j, W i j * gram L i k * gram R j l)) := by
  rw [sample_contraction,model_contraction]

end
end QatlibQuantumMeasurement.Papers.HanGuoWang22
