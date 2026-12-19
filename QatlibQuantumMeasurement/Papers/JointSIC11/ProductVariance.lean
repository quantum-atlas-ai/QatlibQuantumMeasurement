module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The variance approximation of Eq. (42)

For a local SIC the dual Gram entry is d(d+1)δ−1. Expand the
product of its two squared entries and take the expectation for
two independent draws. The state enters through the local and
joint collision identities. This computes the term in Eq. (42)
without giving a finite-sample error estimate for the approximation.
-/

namespace QatlibQuantumMeasurement.Papers.JointSIC11

/-- The purity-dependent terms of Eq. (42), with a = d₁(d₁+1)
and b = d₂(d₂+1). The subtracted one is the constant term in
the product of the two squared overlaps. -/
public theorem product_collisions_eq42 {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (p : ι × κ → ℝ) (a b u v w N : ℝ)
    (hp : ∑ x, p x = 1)
    (hu : a * (∑ i, (∑ j, p (i,j))^2) = 1 + u)
    (hv : b * (∑ j, (∑ i, p (i,j))^2) = 1 + v)
    (hw : a*b * (∑ x, (p x)^2) = 1 + w + u + v) :
    2 / N^2 * ((∑ x, ∑ y, p x * p y *
        (((if x.1 = y.1 then a else 0) - 1) *
         ((if x.2 = y.2 then b else 0) - 1))^2) - 1) =
      2 / N^2 * ((a-2)*(b-2)*(1+w+u+v)+(a-2)*(1+u)+(b-2)*(1+v)) := by
  have he (x y : ι × κ) : p x * p y *
        (((if x.1 = y.1 then a else 0) - 1) *
         ((if x.2 = y.2 then b else 0) - 1))^2 =
      p x * p y + (a-2)*a * (p x * (if x.1 = y.1 then p y else 0)) +
        (b-2)*b * (p x * (if x.2 = y.2 then p y else 0)) +
        (a-2)*(b-2)*(a*b) * (p x * (if x = y then p y else 0)) := by
    by_cases h : x.1 = y.1 <;> by_cases k : x.2 = y.2 <;> simp [Prod.ext_iff, h, k] <;> ring
  have h1 : (∑ x, p x * ∑ y, if x.1 = y.1 then p y else 0) =
      ∑ i, (∑ j, p (i,j))^2 := by
    have hfirst (x : ι × κ) : (∑ y, if x.1 = y.1 then p y else 0) = ∑ j, p (x.1,j) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp
    simp_rw [hfirst]
    rw [Fintype.sum_prod_type]
    simp [← Finset.sum_mul, sq]
  have h2 : (∑ x, p x * ∑ y, if x.2 = y.2 then p y else 0) =
      ∑ j, (∑ i, p (i,j))^2 := by
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp [Fintype.sum_prod_type, ← Finset.sum_mul, sq]
  congr 1
  simp only [he, Finset.sum_add_distrib, ← Finset.mul_sum, hp, mul_one,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, h1, h2, ← sq]
  linear_combination (a-2)*hu + (b-2)*hv + (a-2)*(b-2)*hw

end QatlibQuantumMeasurement.Papers.JointSIC11
