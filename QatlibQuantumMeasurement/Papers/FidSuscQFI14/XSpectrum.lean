module

public import QatlibQuantumMeasurement.Papers.FidSuscQFI14.XState
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The two X-state eigenvalue pairs in (24)–(25)

The characteristic polynomials remain meaningful at zero denominators.
For the displayed eigenvector ratios we retain the nonzero denominator
conditions and check the normalizations.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.FidSuscQFI14.XState

private lemma characteristic (a d : ℝ) (w : ℂ) (x : ℂ) :
    (x • (1:M)-block a d w).det = (x-a)*(x-d)-(normSq w:ℂ) := by
  rw [det_fin_two,← mul_conj]
  simp [block]
  ring

/-- The two characteristic polynomials in parity order, with u
equal to either sign of the square root of the discriminant. -/
public theorem spectrum (a b c d u : ℝ) (w : ℂ)
    (hbc : 0 ≤ b*c) (hu : u^2 = (a-d)^2 + 4*normSq w) (x : ℂ) :
    (x • (1:M)-block a d w).det =
      (x-((a+d+u:ℝ):ℂ)/2)*(x-((a+d-u:ℝ):ℂ)/2) ∧
    (x • (1:M)-block b c (Real.sqrt (b*c))).det = x*(x-((b+c:ℝ):ℂ)) := by
  rw [characteristic,characteristic,normSq_ofReal,Real.mul_self_sqrt hbc]
  constructor
  · have he := congrArg ofReal hu
    push_cast at he ⊢
    linear_combination he/4
  · push_cast
    ring

/-- The two even-parity vectors, including the factor ε±. -/
public theorem outer_vectors (a d u : ℝ) (w : ℂ) (hw : w ≠ 0)
    (hu : u^2 = (a-d)^2 + 4*normSq w) :
    let x := ((a-d+u:ℝ):ℂ)/(2*w)
    let t := Real.sqrt 2 * ‖w‖ / Real.sqrt (u^2+(a-d)*u)
    block a d w *ᵥ ![x,1] = (((a+d+u:ℝ):ℂ)/2) • ![x,1] ∧
      t^2*(normSq x+1) = 1 := by
  intro x t
  have he : 0 < normSq w := normSq_pos.mpr hw
  have hv : 0 < u^2+(a-d)*u := by nlinarith [sq_nonneg (u+(a-d))]
  constructor
  · ext i
    fin_cases i <;> simp [block,mulVec,dotProduct,Fin.sum_univ_two,x]
    · have hh := congrArg ofReal hu
      push_cast at hh
      rw [← mul_conj] at hh
      field_simp
      linear_combination -hh
    · field_simp
      ring
  · have hn : normSq (2:ℂ) = 4 := by norm_num [normSq_apply]
    unfold t x
    rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num),Real.sq_sqrt hv.le,
      ← normSq_eq_norm_sq,normSq_div,map_mul,hn,normSq_ofReal]
    rw [div_mul_eq_mul_div,div_eq_iff hv.ne']
    field_simp
    nlinarith

/-- The odd-parity eigenvector and its stated normalization. -/
public theorem inner_vector {b c : ℝ} (hb : 0 ≤ b) (hc : 0 < c) :
    let x := (Real.sqrt (b/c) : ℂ)
    let t := Real.sqrt (c/(b+c))
    block b c (Real.sqrt (b*c)) *ᵥ ![x,1] = ((b+c:ℝ):ℂ) • ![x,1] ∧
      t^2*(normSq x+1) = 1 := by
  intro x t
  have h1 : Real.sqrt (b*c) = c * Real.sqrt (b/c) := by
    rw [Real.sqrt_mul hb,Real.sqrt_div hb]
    have hs := Real.sq_sqrt hc.le
    field_simp
    rw [hs]
  have h2 : Real.sqrt (b*c) * Real.sqrt (b/c) = b := by
    rw [h1,mul_assoc,Real.mul_self_sqrt (by positivity)]
    field_simp
  constructor
  · ext i
    fin_cases i <;> simp [block,mulVec,dotProduct,Fin.sum_univ_two,x]
    · rw [h1];push_cast;ring
    · rw [← ofReal_mul,h2]
  · unfold t x
    rw [Real.sq_sqrt (by positivity),normSq_ofReal,Real.mul_self_sqrt (by positivity)]
    field_simp

end QatlibQuantumMeasurement.Papers.FidSuscQFI14.XState
