module

public import QatlibQuantumMeasurement.Papers.IonSideband22.PhaseGrid
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Positivity

/-!
# Binomial factors in the multimode displacement formula

Starting at the finite expansion (18), regroup the term of each Fock
index pair in (21). Both binomial upper indices are k, as in (18).
The combined radial power is nonnegative even at the truncation
boundary. The resulting coefficients are used with the sign required
by the population convention (16).
-/

open Finset

namespace QatlibQuantumMeasurement.Papers.IonSideband22

/-- The real radial part of the k-th displacement column at level m,
from the ladder-operator binomial expansion. -/
@[expose] public noncomputable def columnRadius (r : ℝ) (k m : ℕ) : ℝ :=
  Real.exp (-(r^2)/2) / Real.sqrt k.factorial *
    ∑ j ∈ range (min k m + 1),
      (-1:ℝ)^(k-j) * k.choose j * r^(k+m-2*j) * Real.sqrt m.factorial / (m-j).factorial

/-- The two-index coefficient γ of (7) and (21). Here m=n+l, with
the outside factor r^(2k) absorbed in the power inside the sum. -/
@[expose] public noncomputable def radialFactor (r : ℝ) (k m n : ℕ) : ℝ :=
  Real.exp (-(r^2)) / k.factorial *
    ∑ i ∈ range (min k m + 1), ∑ j ∈ range (min k n + 1),
      (-1:ℝ)^(i+j) * k.choose i * k.choose j * r^(2*k+m+n-2*(i+j)) *
        Real.sqrt ((m.factorial : ℝ) * n.factorial) /
          ((m-i).factorial * ((n-j).factorial : ℝ))

private lemma sign_diff (k i : ℕ) (h : i ≤ k) :
    (-1:ℝ)^(k-i) = (-1)^k * (-1)^i := by
  rw [← pow_add, show k+i = k-i+2*i by omega, pow_add, pow_mul]
  norm_num

/-- The double sum in (21) is the product of the two real radial entries
associated with a pair of occupations. -/
public theorem column_product_eq21 (r : ℝ) (k m n : ℕ) :
    columnRadius r k m * columnRadius r k n = radialFactor r k m n := by
  unfold columnRadius radialFactor
  rw [mul_mul_mul_comm, div_mul_div_comm, ← Real.exp_add, Real.mul_self_sqrt (by positivity),
    show -(r^2)/2 + -(r^2)/2 = -(r^2) by ring, Finset.sum_mul]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  rw [mul_sum]
  refine sum_congr rfl fun j hj => ?_
  have hi' : i ≤ k ∧ i ≤ m := by simpa using hi
  have hj' : j ≤ k ∧ j ≤ n := by simpa using hj
  have hs : (-1:ℝ)^(k-i) * (-1)^(k-j) = (-1)^(i+j) := by
    rw [sign_diff _ _ hi'.1, sign_diff _ _ hj'.1, mul_mul_mul_comm, ← pow_add, ← pow_add,
      ← two_mul, pow_mul]
    norm_num
  rw [div_mul_div_comm, ← hs, Real.sqrt_mul (by positivity),
    show 2*k+m+n-2*(i+j) = (k+m-2*i)+(k+n-2*j) by omega, pow_add r]
  ring

variable {d n : ℕ}

/-- The d-mode radial column at fixed output k. -/
@[expose] public noncomputable def productColumn (r : Fin d → ℝ) (k : Fin d → ℕ)
    (a : Occupation d n) : ℂ := ↑(∏ j, columnRadius (r j) (k j) (a j).val)

/-- Corrected version of (20) for all modes simultaneously, with the
explicit factorial and binomial products of (21). The frequency is −l
when extracting entries with row minus column equal to l. -/
public theorem corrected_product_eq20 (r : Fin d → ℝ) (k : Fin d → ℕ)
    (ρ : Occupation d n → Occupation d n → ℂ) (l : PhaseGrid d n) :
    dft (displaced (productColumn r k) k ρ) (-l) =
      ∑ a, ∑ b, if offset a b = l then
        (↑(∏ j, radialFactor (r j) (k j) (a j).val (b j).val) : ℂ) * ρ a b else 0 := by
  rw [corrected_dft_eq6]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  have he : offset b a = -offset a b := by
    ext i
    simp only [offset, Pi.neg_apply, neg_sub]
  simp only [he, neg_inj]
  rw [productColumn, productColumn, Complex.star_def, Complex.conj_ofReal,
    ← Complex.ofReal_mul, ← prod_mul_distrib]
  simp_rw [column_product_eq21]

end QatlibQuantumMeasurement.Papers.IonSideband22
