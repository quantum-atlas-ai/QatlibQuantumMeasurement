module

public import QatlibQuantumMeasurement.Papers.HanGuoWang22.Histogram
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Pi

@[expose] public section

/-!
# Equations (2)–(6), physical indices and unchanged bonds

A site accesses two adjacent auxiliary labels. The site-to-bond maps
specify which labels are shared, and the local basis can represent a
pair of operator indices or a measurement outcome. The rows of M
include the index reversal in the trace pairing.
-/

namespace QatlibQuantumMeasurement.Papers.HanGuoWang22

noncomputable section

variable {S J X Y : Type*} [Fintype S] [DecidableEq S]
  [Fintype J] [DecidableEq J] (B : J → Type*) [∀ j, Fintype (B j)]
  (l r : S → J)

abbrev Core (B : J → Type*) (l r : S → J) (X : Type*) :=
  (i : S) → B (l i) → B (r i) → X → ℂ

def train (W : Core B l r X) (x : S → X) :=
  ∑ b : (j : J) → B j, ∏ i, W i (b (l i)) (b (r i)) (x i)

variable [Fintype X] [Fintype Y]

def physical (M : Y → X → ℂ) (W : Core B l r X) : Core B l r Y :=
  fun i a b y => ∑ x, M y x * W i a b x

omit [Fintype Y] in
/-- Eq. (4). The output still uses the identical family B of bond
types, without taking a tensor product of bond spaces. -/
theorem apply_local (M : Y → X → ℂ) (W : Core B l r X) (y : S → Y) :
    train B l r (physical B l r M W) y =
      ∑ x : S → X, (∏ i, M (y i) (x i)) * train B l r W x := by
  unfold train physical
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm (s:=Finset.univ) (t:=Finset.univ)
    (f:=fun (x : S → X) (b : (j : J) → B j) =>
      (∏ i, M (y i) (x i)) * ∏ i, W i (b (l i)) (b (r i)) (x i))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.prod_sum]
  simp_rw [Finset.prod_mul_distrib]

omit [Fintype S] [DecidableEq S] [Fintype J] [DecidableEq J] [∀ j, Fintype (B j)] in
private lemma invert_core [DecidableEq X] (M : Y → X → ℂ) (D : X → Y → ℂ)
    (h : ∀ x z, ∑ y, D x y * M y z = if x=z then 1 else 0)
    (W : Core B l r X) : physical B l r D (physical B l r M W) = W := by
  funext i a b x
  simp only [physical,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul,h]
  simp

/-- Applying the local dual to the observed probability tensor
recovers the full operator entry by entry. -/
theorem invert_local [DecidableEq X] (M : Y → X → ℂ) (D : X → Y → ℂ)
    (h : ∀ x z, ∑ y, D x y * M y z = if x=z then 1 else 0)
    (W : Core B l r X) (x : S → X) :
    (∑ y : S → Y, (∏ i, D (x i) (y i)) * train B l r (physical B l r M W) y) =
      train B l r W x := by
  rw [← apply_local,invert_core B l r M D h]

omit [Fintype X] [DecidableEq S] in
/-- A word is represented by one delta per site and a singleton label
at each bond. -/
theorem one_hot_train [DecidableEq X] (x y : S → X) :
    train (fun _ : J => Unit) l r (fun i _ _ v => if v = x i then 1 else 0) y =
      (oneHot x y : ℂ) ∧ Fintype.card Unit = 1 := by
  refine ⟨?_,by simp⟩
  by_cases h : y = x
  · simp [train,oneHot,h]
  · obtain ⟨i,hi⟩ : ∃ i, y i ≠ x i := by simpa [funext_iff] using h
    have hz : (∏ j, if y j = x j then (1:ℂ) else 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
    simp [train,hz,oneHot,h]

end
end QatlibQuantumMeasurement.Papers.HanGuoWang22
