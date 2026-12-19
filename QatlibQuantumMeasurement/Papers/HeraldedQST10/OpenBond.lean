module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# An untested virtual bond in the trace construction

A site has two binary labels and the tensors in (3) are the four
normalized matrix units. Each edge carries a maximally entangled pair.
The trace closes the third edge while the two tests in (5) omit it.
Changing only the phase of that edge gives an orthogonal state with
exactly the same two tested reductions.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10

namespace EndBond

local notation "Q" => Fin 2
local notation "S" => Fin 2 × Fin 2
local notation "M" => Matrix (Fin 2) (Fin 2) ℂ

@[expose] public section

noncomputable def r : ℂ := (Real.sqrt 2 : ℂ) / 2
noncomputable def tensor (s : S) : M := Matrix.single s.1 s.2 r

theorem rr : r * r = 1/2 := by
  have he : (Real.sqrt 2 : ℂ)^2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  unfold r
  linear_combination he / 4

theorem rs : star r = r := by simp [r]

/-- The gauge required before Eq. (4) and the injectivity test at
both measured bonds hold already for a single physical site per block. -/
theorem canonical_injective :
    (∑ s : S, tensor s * (tensor s)ᴴ) = 1 ∧
      Function.Injective (fun X : M => fun u v : S => (X * tensor u * tensor v).trace) := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Fintype.sum_prod_type,Fin.sum_univ_two,tensor,Matrix.single_apply,
        Matrix.sum_apply,rs,rr] <;> norm_num
  · intro X Y he
    ext i j
    have h := congrFun (congrFun he (j,0)) (0,i)
    fin_cases i <;> fin_cases j <;>
      simp [tensor,trace,mul_apply,single_apply,Fin.sum_univ_two,mul_assoc,rr] at h <;>
      simpa using h

noncomputable def closed (a b c : S) : ℂ := (tensor a * tensor b * tensor c).trace

theorem closed_eq (a b c : S) :
    closed a b c = if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then r^3 else 0 := by
  unfold closed tensor
  rw [Matrix.mul_assoc,Matrix.trace_single_mul,smul_eq_mul]
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,ite_mul,mul_ite]
  split_ifs <;> first | ring1 | grind

def edgeSign (i : Q) : ℂ := if i = 0 then 1 else -1
noncomputable def changed (a b c : S) : ℂ := edgeSign a.1 * closed a b c

private theorem ss (i : Q) : edgeSign i * star (edgeSign i) = 1 := by
  unfold edgeSign
  split <;> simp

private theorem entry (a b c : S) :
    closed a b c * star (closed a b c) =
      if a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1 then 1/8 else 0 := by
  rw [closed_eq]
  split
  · rw [star_pow,rs,← mul_pow,rr]; norm_num
  · simp

/-- Both states have unit norm and their inner product vanishes. -/
theorem orthogonal_pair :
    (∑ a, ∑ b, ∑ c, closed a b c * star (closed a b c)) = 1 ∧
    (∑ a, ∑ b, ∑ c, changed a b c * star (changed a b c)) = 1 ∧
    (∑ a, ∑ b, ∑ c, changed a b c * star (closed a b c)) = 0 := by
  have h (a b c) : changed a b c * star (changed a b c) =
      closed a b c * star (closed a b c) := by
    rw [changed,star_mul]
    linear_combination closed a b c * star (closed a b c) * ss a.1
  have h' (a b c) : changed a b c * star (closed a b c) =
      edgeSign a.1 * (closed a b c * star (closed a b c)) := by rw [changed,mul_assoc]
  simp_rw [h,h',entry]
  norm_num [Fintype.sum_prod_type,Fin.sum_univ_two,edgeSign]

/-- Equality of the two full reduced density matrices on blocks 12 and
23, not just equality of the diagonal distributions. -/
theorem equal_reductions :
    (∀ a b u v, ∑ c, changed a b c * star (changed u v c) =
      ∑ c, closed a b c * star (closed u v c)) ∧
    (∀ b c u v, ∑ a, changed a b c * star (changed a u v) =
      ∑ a, closed a b c * star (closed a u v)) := by
  constructor
  · intro a b u v
    apply Finset.sum_congr rfl
    intro c _
    by_cases he : a.1 = u.1
    · rw [changed,changed,star_mul,he]
      linear_combination closed a b c * star (closed u v c) * ss u.1
    · simp only [changed,closed_eq]
      split_ifs <;> first | simp; done | grind
  · intro b c u v
    apply Finset.sum_congr rfl
    intro a _
    rw [changed,changed,star_mul]
    linear_combination closed a b c * star (closed a u v) * ss a.1

end
end EndBond
end QatlibQuantumMeasurement.Papers.HeraldedQST10
