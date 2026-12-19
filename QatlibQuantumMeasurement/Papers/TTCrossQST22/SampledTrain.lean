module

public import QatlibQuantumMeasurement.Papers.TTCrossQST22.MatrixCross
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Cross reconstruction in Fig. 2

The stored data consist of the selected columns of each unfolding
and the final row tensor. The pivot is a submatrix of the stored
columns. The certificate checks that these are entries of the
original tensor and that the selection preserves rank at every step.
-/

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

open Matrix
noncomputable section

abbrev Word (n : ℕ) := Fin n → Fin 4
abbrev Table (r n : ℕ) := Matrix (Fin r) (Word n) ℂ

def unfoldSite {r n : ℕ} (A : Table r (n+1)) :
    Matrix (Fin r × Fin 4) (Word n) ℂ :=
  Matrix.of fun i y => A i.1 (Fin.cons i.2 y)

inductive Samples : ℕ → ℕ → Type
  | last {r : ℕ} (A : Table r 1) : Samples r 1
  | next {r s n : ℕ} (C : Matrix (Fin r × Fin 4) (Fin s) ℂ)
      (rows : Fin s → Fin r × Fin 4) (tail : Samples s (n+1)) : Samples r (n+2)

namespace Samples

def read : {r n : ℕ} → Samples r n → Table r n
  | _,_,last A => A
  | _,_,next C rows tail =>
    Matrix.of fun i w =>
      (C * (C.submatrix rows id)⁻¹ * tail.read) (i,w 0) (Fin.tail w)

def slots : {r n : ℕ} → Samples r n → ℕ
  | r,_,last _ => r*4
  | r,_,@next _ s _ _ _ tail => r*4*s + tail.slots

def valid (χ : ℕ) : {r n : ℕ} → Samples r n → Table r n → Prop
  | r,_,last B,A => r ≤ χ ∧ A = B
  | r,_,@next _ s _ C rows tail,A =>
    r ≤ χ ∧ s ≤ χ ∧ ∃ cols : Fin s → _,
      C = (unfoldSite A).submatrix id cols ∧
      IsUnit (C.submatrix rows id).det ∧
      (C.submatrix rows id).rank = (unfoldSite A).rank ∧
      valid χ tail ((unfoldSite A).submatrix rows id)

/-- The recursive cross uses the actual pivot inside each column
block. Only these blocks and the last table enter the evaluator. -/
theorem read_exact {χ r n : ℕ} (s : Samples r n) (A : Table r n) (h : s.valid χ A) :
    s.read = A := by
  induction s with
  | last B => exact h.2.symm
  | next C rows tail ih =>
    obtain ⟨_,_,cols,rfl,hd,hr,ht⟩ := h
    have he := cross_exact (unfoldSite A) rows cols hd hr
    ext i w
    rw [read,of_apply,ih _ ht]
    simp only [submatrix_submatrix,Function.id_comp,Function.comp_id]
    rw [← he]
    simp [unfoldSite]

/-- The 4Nχ² estimate counts exact samples given successful pivots.
It excludes any search for these pivots. -/
theorem slot_bound {χ r n : ℕ} (s : Samples r n) (A : Table r n) (h : s.valid χ A)
    (hχ : 1 ≤ χ) : s.slots ≤ n*(4*χ^2) := by
  induction s with
  | last B =>
    rw [slots,one_mul]
    have hh := Nat.mul_le_mul h.1 hχ
    rw [sq]
    rw [mul_one] at hh
    rw [mul_comm _ 4]
    exact Nat.mul_le_mul_left 4 hh
  | @next r t n C rows tail ih =>
    obtain ⟨hr,ht,_,_,_,_,he⟩ := h
    have hb : r*4*t ≤ 4*χ^2 := by
      rw [mul_comm r, mul_assoc, sq]
      exact Nat.mul_le_mul_left 4 (Nat.mul_le_mul hr ht)
    rw [slots,show n+2 = (n+1)+1 by rfl,Nat.add_mul _ 1,one_mul,add_comm (r*4*t)]
    exact Nat.add_le_add (ih _ he) hb

end Samples
end
end QatlibQuantumMeasurement.Papers.TTCrossQST22
