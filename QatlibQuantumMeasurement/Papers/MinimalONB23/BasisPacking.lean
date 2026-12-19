module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.TreeRecovery
import Mathlib.Tactic.LinearCombination

/-!
# Orthogonality of the two recursive rows, §2.3

For equal mixing the printed phase in (17) can repeat the row in (16).
Using the same ket phase in (16) and (17) gives a square transform
preserving all inner products, on any full binary tree.
-/

open Complex
open scoped ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.MinimalONB23.Tree

variable {ι : Type*}
local notation "V" => ι → ℂ

/-- Page 2 charges one fixed-cost two by two solve per internal node. -/
public noncomputable def solveCost (c : ℝ) : Tree ι → ℝ
  | tip _ => 0
  | join l r => l.solveCost c + r.solveCost c + c

/-- Exact linear dependence under the stated cost model. -/
public theorem solve_cost (t : Tree ι) (c : ℝ) :
    t.solveCost c = c*t.leaves.length - c := by
  induction t with
  | tip => simp [solveCost,leaves]
  | join l r hl hr =>
    simp only [solveCost,leaves,List.length_append,Nat.cast_add,hl,hr]
    ring

private theorem split_inner (a b c d z : ℂ) (hz : star z * z = 1) :
    star ((a+z*b)/(Real.sqrt 2:ℂ)) * ((c+z*d)/(Real.sqrt 2:ℂ)) +
    star ((a-z*b)/(Real.sqrt 2:ℂ)) * ((c-z*d)/(Real.sqrt 2:ℂ)) =
    star a*c + star b*d := by
  have h : (Real.sqrt 2:ℂ) * (Real.sqrt 2:ℂ) = 2 := by
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  rw [star_div₀,star_div₀,star_add,star_sub,star_mul,show star (Real.sqrt 2:ℂ) = (Real.sqrt 2:ℂ) by simp,
    div_mul_div_comm,div_mul_div_comm,h]
  linear_combination star b*d*hz

/-- A tree's canonical-basis scalar product. -/
public noncomputable def leafGram (x y : V) : Tree ι → ℂ
  | tip i => star (x i) * y i
  | join l r => l.leafGram x y + r.leafGram x y

/-- Scalar product over the measured rows (16), one per merge. -/
public noncomputable def internalGram (z : ℂ) (x y : V) : Tree ι → ℂ
  | tip _ => 0
  | join l r =>
    let f := fun u => (l.carry ⟨z,z⟩ u + z * r.carry ⟨z,z⟩ u) / (Real.sqrt 2:ℂ)
    l.internalGram z x y + r.internalGram z x y + star (f x) * f y

/-- The corrected construction has one coefficient per leaf and
preserves the full scalar product, including the final completion row. -/
public theorem corrected_basis (t : Tree ι) (z : ℂ) (hz : star z * z = 1) (x y : V) :
    t.merges + 1 = t.leaves.length ∧
    t.internalGram z x y + star (t.carry ⟨z,z⟩ x) * t.carry ⟨z,z⟩ y =
      t.leafGram x y := by
  refine ⟨t.solve_count.1,?_⟩
  induction t with
  | tip i => simp [internalGram,leafGram,carry]
  | join l r hl hr =>
    simp only [internalGram,leafGram,carry,← hl,← hr]
    rw [add_assoc, split_inner _ _ _ _ _ hz]
    ring

/-- At φ=π/2 the two printed ket coefficients of the second input
are both i/√2. For a normalized two-leaf input both bra readings
equal one. Even the two internal rows of a three-leaf tree then
exceed the total input norm. -/
public theorem printed_rows_collide :
    let s := ((Real.sqrt 2:ℝ):ℂ)
    let a := 1/s
    let b := I/s
    let r := (a+(-I)*b)/s
    let u := (a-I*b)/s
    normSq a + normSq b = 1 ∧ r = 1 ∧ u = 1 ∧
      1 < normSq r + normSq ((u + (-I)*0)/s) := by
  intro s a b r u
  have hs : s*s = 2 := by
    unfold s
    rw [← ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    simp
  have hn : normSq s = 2 := by
    unfold s
    rw [normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  have hr : r = 1 := by
    unfold r a b
    rw [← mul_div_assoc,← add_div,neg_mul,I_mul_I,show (1 + -(-1):ℂ)/s/s = (1 + -(-1):ℂ)/(s*s) by ring, hs]
    norm_num
  have hu : u = 1 := by simpa [r,u,sub_eq_add_neg] using hr
  refine ⟨?_,hr,hu,?_⟩
  · norm_num [a,b,normSq_div,hn]
  · rw [hr,hu]
    norm_num [normSq_div,hn]

end QatlibQuantumMeasurement.Papers.MinimalONB23.Tree
