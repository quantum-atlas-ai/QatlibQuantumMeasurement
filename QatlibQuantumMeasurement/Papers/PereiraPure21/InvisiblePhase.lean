module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-! ## A rank-zero system after (15)

The two reduced kets are the positive X and Y eigenvectors, each
scaled by 1/√2. The plus bra has relative coefficient z = 1 or −i.
Every outcome of (24), including the unused final one, is tested.
-/

@[expose] public section
open Complex
namespace QatlibQuantumMeasurement.Papers.PereiraPure21
noncomputable section

def testKet (t : ℂ) : Fin 4 → ℂ := ![1/2, 1/2, t/2, t*I/2]

/-- Probabilities of the four rows in (24), in order. -/
def jointRows (z : ℂ) (x : Fin 4 → ℂ) : Fin 4 → ℝ :=
  ![normSq (x 0 + z*x 1)/2, normSq (x 2 + z*x 3)/2,
    normSq (x 0 - z*x 1 + z*(x 2 - z*x 3))/4, normSq (x 0 - z*x 1 - z*(x 2 - z*x 3))/4]

/-- Every point of the phase circle gives a distinct ray with the same
canonical, X-tree and Y-tree statistics. -/
theorem invisible_phase (t : ℂ) (ht : normSq t = 1) :
    (∀ i, normSq (testKet t i) = 1/4) ∧
    jointRows 1 (testKet t) = jointRows 1 (testKet 1) ∧
    jointRows (-I) (testKet t) = jointRows (-I) (testKet 1) ∧
    (∀ u a : ℂ, (∀ i, testKet t i = a * testKet u i) → t = u) := by
  have factor (v : ℂ) : normSq (t*v) = normSq v := by rw [normSq_mul, ht, one_mul]
  refine ⟨?_,?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [testKet,normSq_div,normSq_mul,ht]
  · have plus : t/2 + t*I/2 = t*(1/2 + I/2) := by ring
    have minus : t/2 - t*I/2 = t*(1/2 - I/2) := by ring
    simp [jointRows, testKet, plus, minus, factor]
    rw [← neg_sub (I/2) (2:ℂ)⁻¹, normSq_neg]
  · have plus : t/2 + -I*(t*I/2) = t*(1/2 + -I*(I/2)) := by ring
    have minus (x : ℂ) : x/2 - -I*(x*I/2) = 0 := by
      linear_combination (x/2)*I_sq
    simp only [jointRows, testKet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      plus, factor, minus]
    simp
  · intro u a h
    have h0 : 1/2 = a*(1/2) := h 0
    have h2 : t/2 = a*(u/2) := h 2
    linear_combination 2*h2 - 2*u*h0

end
end QatlibQuantumMeasurement.Papers.PereiraPure21
