module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! ## Distribution of the relative frequencies, (5.7) and Appendix B

All expectations are finite sums. The hypotheses specify the marginal
probabilities and the product law for distinct draws. Unlike the printed
mixed moment, a product of counts is never negative.
-/

@[expose] public section
namespace QatlibQuantumMeasurement.Papers.Medlock20
noncomputable section
variable {Ω J : Type*} [Fintype Ω] [DecidableEq J] {L : ℕ}

def avg (w : Ω → ℝ) (f : Ω → ℝ) := ∑ x, w x * f x

def hit (X : Fin L → Ω → J) (i : Fin L) (a : J) (x : Ω) : ℝ := if X i x = a then 1 else 0

def count (X : Fin L → Ω → J) (a : J) (x : Ω) := ∑ i, hit X i a x

def err (X : Fin L → Ω → J) (p s : J → ℝ) (a : J) (x : Ω) :=
  (count X a x / L - p a) / s a

variable {w : Ω → ℝ} {X : Fin L → Ω → J} {p : J → ℝ}

private theorem first (hm : ∀ i a, avg w (hit X i a) = p a) (a : J) :
    avg w (count X a) = L * p a := by
  unfold avg count
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simpa [avg] using show (∑ i, avg w (hit X i a)) = L*p a by simp [hm]

private theorem second (hm : ∀ i a, avg w (hit X i a) = p a)
    (hi : ∀ i j, i ≠ j → ∀ a b, avg w (fun x => hit X i a x * hit X j b x) = p a * p b)
    (a b : J) : avg w (fun x => count X a x * count X b x) =
      L * ((if a=b then p a else 0) + (L-1:ℝ)*p a*p b) := by
  have eq (i j : Fin L) :
      avg w (fun x => hit X i a x * hit X j b x) = p a*p b +
        (if j=i then (if a=b then p a else 0) - p a*p b else 0) := by
    by_cases h : j=i
    · subst j
      rw [ite_eq_left rfl,add_sub_cancel]
      by_cases he : a=b
      · subst b
        rw [ite_eq_left rfl, ← hm i a]
        unfold avg
        exact Finset.sum_congr rfl fun x _ => by by_cases h : X i x = a <;> simp [hit,h]
      simp [avg,hit,he]
      exact Finset.sum_eq_zero fun x _ => by
        by_cases hx : X i x = a <;> simp [hx,he]
    rw [hi i j (Ne.symm h),ite_eq_right h,add_zero]
  calc
    _ = ∑ i, ∑ j, avg w (fun x => hit X i a x * hit X j b x) := by
      simp only [avg,count,Finset.sum_mul,Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_rhs => rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = _ := by
      simp only [eq,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
        Fintype.card_fin,nsmul_eq_mul,Finset.sum_ite_eq',Finset.mem_univ,ite_true]
      ring

private theorem covariance (hw : ∑ x, w x = 1) (hL : 0<L)
    (hm : ∀ i a, avg w (hit X i a) = p a)
    (hi : ∀ i j, i ≠ j → ∀ a b, avg w (fun x => hit X i a x * hit X j b x) = p a * p b)
    (s : J → ℝ) (a b : J) :
    avg w (fun x => err X p s a x * err X p s b x) =
      ((if a=b then p a else 0) - p a*p b) / (L * (s a*s b)) := by
  have h := second hm hi a b
  have hl : (L:ℝ) ≠ 0 := by positivity
  calc
    _ = (avg w (fun x => count X a x * count X b x) -
        L*p b*avg w (count X a) - L*p a*avg w (count X b) +
        L^2 * p a * p b * ∑ x, w x) / (L^2 * (s a*s b)) := by
      simp only [avg,Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib,
        Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      unfold err
      rw [div_mul_div_comm,← mul_div_assoc,← div_div _ ((L:ℝ)^2) (s a*s b)]
      congr 1
      field_simp
      ring
    _ = _ := by
      rw [h,first hm,first hm,hw,← div_div _ (L:ℝ) (s a*s b),← div_div _ ((L:ℝ)^2) (s a*s b)]
      congr 1
      field_simp
      ring

/-- Centering and diagonal entries of (5.7), for sₐ = √tr(Eₐ). -/
theorem diagonal_error (hw : ∑ x, w x = 1) (hL : 0<L)
    (hm : ∀ i a, avg w (hit X i a) = p a)
    (hi : ∀ i j, i ≠ j → ∀ a b, avg w (fun x => hit X i a x * hit X j b x) = p a * p b)
    (s : J → ℝ) (a : J) :
    avg w (err X p s a) = 0 ∧
    avg w (fun x => (err X p s a x)^2) = p a * (1-p a) / (L * (s a)^2) := by
  constructor
  · have he := first hm a
    have hn : (L:ℝ) ≠ 0 := by positivity
    unfold avg at he ⊢
    simp only [err,← mul_div_assoc,mul_sub,← Finset.sum_div,Finset.sum_sub_distrib,
      ← Finset.sum_mul,hw,he]
    rw [mul_div_cancel_left₀ _ hn]
    ring
  · simp_rw [sq]
    rw [covariance hw hL hm hi]
    simp [mul_sub]

/-- Distinct counts and the corresponding errors, correcting (B.6)–(B.7). -/
theorem mixed_moment (hw : ∑ x, w x = 1) (hL : 0<L)
    (hm : ∀ i a, avg w (hit X i a) = p a)
    (hi : ∀ i j, i ≠ j → ∀ a b, avg w (fun x => hit X i a x * hit X j b x) = p a * p b)
    (s : J → ℝ) {a b : J} (hab : a ≠ b) :
    avg w (fun x => count X a x * count X b x) = L * (L-1:ℝ)*p a*p b ∧
    avg w (fun x => err X p s a x * err X p s b x) = -(p a*p b) / (L * (s a*s b)) := by
  rw [second hm hi,covariance hw hL hm hi]
  simp [hab,mul_assoc]

/-- A single trial with two equally likely outcomes contradicts both
printed mixed moments. The normalized errors here have unit scale. -/
theorem one_trial :
    let w := fun _ : Fin 2 => (1:ℝ)/2
    let X := fun _ : Fin 1 => id (α := Fin 2)
    avg w (fun x => count X 0 x * count X 1 x) = 0 ∧
      avg w (fun x => err X w (fun _ => 1) 0 x * err X w (fun _ => 1) 1 x) = -1/4 := by
  norm_num [avg,count,err,hit,Fin.sum_univ_two]

end
end QatlibQuantumMeasurement.Papers.Medlock20
