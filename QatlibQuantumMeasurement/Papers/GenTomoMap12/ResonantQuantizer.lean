module

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Resonance in the operator quantizer of Eqs. (28) and (38)

In one mode take B = 4π I, C = 0. In units with ℏ = 1 the shifted oscillator
is 4π times a unitary translate of the number operator plus one half.
We use this standard spectral model directly, with an arbitrary Hilbert
basis at each displacement. Every spectral phase collapses to exp(iX).

Test the proposed weak integral against the first two number states. The
two scalar integrands coincide for every X and every displacement, regardless
of which tomogram supplies the weight. No integration prescription acting
on those integrands can produce the two different diagonal entries of the
vacuum projector.
-/

open Complex
open scoped InnerProductSpace

namespace QatlibQuantumMeasurement.Papers.GenTomoMap12

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Spectral form of ⟨v, exp(i(XI − Hᵣ))v⟩ in the shifted number basis b. -/
public noncomputable def resonantDiagonal (b : HilbertBasis ℕ ℂ H) (X : ℝ) (v : H) : ℂ :=
  ∑' n : ℕ, Complex.exp (I * ((X : ℂ) - 4 * Real.pi * (n + (1 : ℂ) / 2))) *
    (⟪v, b n⟫_ℂ * ⟪b n, v⟫_ℂ)

private lemma periodic (X : ℝ) (n : ℕ) :
    Complex.exp (I * ((X : ℂ) - 4 * Real.pi * (n + (1 : ℂ) / 2))) =
      Complex.exp (I * X) := by
  rw [show I * ((X : ℂ) - 4 * Real.pi * (n + (1 : ℂ) / 2)) =
    I * X - ((↑(2 * n + 1) : ℂ) * (2 * Real.pi * I)) by push_cast; ring,
    Complex.exp_sub, Complex.exp_nat_mul_two_pi_mul_I, div_one]

private lemma resonant (b : HilbertBasis ℕ ℂ H) (X : ℝ) (v : H) (hv : ‖v‖ = 1) :
    resonantDiagonal b X v = Complex.exp (I * X) := by
  simp only [resonantDiagonal, periodic, tsum_mul_left, b.tsum_inner_mul_inner,
    inner_self_eq_norm_sq_to_K, hv, RCLike.ofReal_one, one_pow, mul_one]

/-- Counterexample e003. B is nonsingular. In every translated oscillator
basis the quantizer has the same diagonal on both test vectors. Even with
arbitrary common scalar weights, the reconstruction cannot agree with the
vacuum projector on both diagonal entries. -/
public theorem erratum_e003_resonant_quantizer
    (fock : HilbertBasis ℕ ℂ H) (shifted : ℝ × ℝ → HilbertBasis ℕ ℂ H)
    (weight : ℝ × ℝ → ℝ → ℂ) (integrate : ((ℝ × ℝ) → ℝ → ℂ) → ℂ) :
    ((4 * Real.pi) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).det ≠ 0 ∧
    ¬ ∀ v : H, integrate (fun r X => weight r X * resonantDiagonal (shifted r) X v) =
      ⟪v, fock 0⟫_ℂ * ⟪fock 0, v⟫_ℂ := by
  refine ⟨by simp [Real.pi_ne_zero], ?_⟩
  intro he
  have h0 := he (fock 0)
  have h1 := he (fock 1)
  have hon := orthonormal_iff_ite.mp fock.orthonormal
  simp only [resonant _ _ _ (fock.orthonormal.1 _), hon] at h0 h1
  have h := h0.symm.trans h1
  norm_num at h

end QatlibQuantumMeasurement.Papers.GenTomoMap12
