module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts
import Mathlib.Algebra.BigOperators.Fin

/-!
# Literal operator order in Eq. (3)

On the two-photon sector use |20⟩, |11⟩, |02⟩ in that order. The single
annihilation maps to the sector |10⟩, |01⟩. Products of propagated
number operators need not be Hermitian. A normally ordered correlation
would be a different observable.
-/

open Complex Matrix
open scoped ComplexOrder ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

/-- Annihilation of one photon in the selected output row of Eq. (2). -/
public noncomputable def lowerTwo (v : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 3) ℂ :=
  !![(Real.sqrt 2 : ℂ)*conj (v 0), conj (v 1), 0;
    0, conj (v 0), (Real.sqrt 2 : ℂ)*conj (v 1)]

public noncomputable def twoNumber (v : Fin 2 → ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  (lowerTwo v)ᴴ * lowerTwo v

/-- At zero detuning take two different detectors in the first guide,
at phases 0 and π/4. The ordered product has a non-real expectation. -/
public theorem ordered_product_nonreal :
    ∃ ρ : Matrix (Fin 3) (Fin 3) ℂ, ρ.PosSemidef ∧ ρ.trace = 1 ∧
      (ρ * twoNumber (transfer 0 1 0 0) *
        twoNumber (transfer 0 1 (Real.pi/4) 0)).trace.im = Real.sqrt 2/4 ∧
      0 < Real.sqrt 2/4 := by
  let v : Fin 3 → ℂ := ![1,1,0]
  refine ⟨(1/2:ℝ) • vecMulVec v (star v),
    (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_, ?_, by positivity⟩
  · norm_num [v, Matrix.trace, Fin.sum_univ_succ, vecMulVec, Complex.real_smul]
  have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  norm_num [v, Matrix.trace, Matrix.mul_apply, conjTranspose_apply,
    Fin.sum_univ_succ, vecMulVec, Complex.real_smul, twoNumber, lowerTwo, transfer,
    Real.cos_pi_div_four, Real.sin_pi_div_four, Complex.mul_im, Complex.mul_re]
  ring_nf
  have h3 : Real.sqrt 2 ^ 3 = Real.sqrt 2 * 2 := by rw [show 3=1+2 by rfl, pow_add, pow_one, h]
  have h5 : Real.sqrt 2 ^ 5 = Real.sqrt 2 * 4 := by
    rw [show 5=1+2*2 by rfl,pow_add,pow_mul,pow_one,h]
    ring
  norm_num [h3,h5]
  all_goals ring

end QatlibQuantumMeasurement.Papers.InlinePhoton18
