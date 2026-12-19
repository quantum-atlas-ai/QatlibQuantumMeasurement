module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts
import Mathlib.Tactic.LinearCombination

/-!
# Revival under symmetric amplitude loss

In the conditional surviving single-photon model a cross section
attenuates both guide amplitudes by the same scalar. The phases
between successive sections may be different.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

private theorem transfer_add (b c θ φ : ℝ) (h : b^2+c^2 = 1) :
    transfer b c θ * transfer b c φ = transfer b c (θ + φ) := by
  have hh : (b:ℂ)^2 + (c:ℂ)^2 = 1 := by exact_mod_cast h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [transfer, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add]
  all_goals ring_nf
  all_goals simp [I_sq]
  all_goals linear_combination -Complex.sin θ * Complex.sin φ * hh

/-- Each pair gives a phase increment and the common real attenuation
of the two transmitted amplitudes at the end of that increment. -/
public noncomputable def lossyPath (b c : ℝ) : List (ℝ × ℝ) → ModeMatrix
  | [] => 1
  | (θ,a) :: rest => (a:ℂ) • (transfer b c θ * lossyPath b c rest)

/-- For a full period the surviving output operator is the input times
the product of power transmissions. This statement assumes equal loss
within each pair and does not include the lost-photon sector. -/
public theorem symmetric_revival (b c : ℝ) (h : b^2 + c^2 = 1)
    (path : List (ℝ × ℝ)) (hp : (path.map Prod.fst).sum = 2 * Real.pi)
    (ρ : ModeMatrix) :
    lossyPath b c path * ρ * (lossyPath b c path)ᴴ =
      (((path.map Prod.snd).prod:ℂ)^2) • ρ := by
  have he (L : List (ℝ × ℝ)) : lossyPath b c L =
      ((L.map Prod.snd).prod : ℂ) • transfer b c (L.map Prod.fst).sum := by
    induction L with
    | nil => simp [lossyPath, transfer_zero_phase]
    | cons s l ih =>
      rcases s with ⟨θ,a⟩
      simp only [lossyPath, ih, Matrix.mul_smul, transfer_add b c _ _ h, smul_smul, List.map_cons,
        List.prod_cons, List.sum_cons, Complex.ofReal_mul]
  have ht : transfer b c (2*Real.pi) = 1 := by
    rw [two_mul, transfer_add_pi, show transfer b c Real.pi = -transfer b c 0 by
      simpa only [zero_add] using transfer_add_pi b c 0, neg_neg, transfer_zero_phase]
  rw [he,hp,ht, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul,
    Matrix.one_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Complex.star_def,
    Complex.conj_ofReal, smul_smul, sq]

end QatlibQuantumMeasurement.Papers.InlinePhoton18
