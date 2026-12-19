module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Continuous two-particle projection

Equations (3.2)–(3.7) and (B4)–(B6) of arXiv:0812.0636v1.
The delta on the diagonal acts on a test function Φ by restriction to
g(t) = Φ(t,t). The total momentum differentiates along (1,1), so its
transpose acts by i g' in the bilinear distribution pairing. The two
chirps and the diagonal state need no fictitious L² normalization.
-/

open MeasureTheory Complex
open scoped Real ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.PartialMUB08

/-- Coordinate representative in (B5). -/
public noncomputable def chirp (b c x : ℝ) : ℂ :=
  (Real.sqrt (2 * π) : ℂ)⁻¹ * exp (I * Complex.ofReal (b / 2 * x ^ 2 + c * x))

private lemma dChirp (b c x : ℝ) :
    HasDerivAt (chirp b c) (I * ↑(b * x + c) * chirp b c x) x := by
  have dp : HasDerivAt (fun y : ℝ => b / 2 * y ^ 2 + c * y) (b * x + c) x := by
    convert (((hasDerivAt_id' x).pow 2).const_mul (b / 2)).fun_add
      ((hasDerivAt_id' x).const_mul c) using 1
    ring
  convert (dp.ofReal_comp.const_mul I).cexp.const_mul (Real.sqrt (2 * π) : ℂ)⁻¹ using 1
  all_goals unfold chirp
  · rfl
  ring

private lemma chirpCont (b c : ℝ) : Continuous (chirp b c) :=
  continuous_iff_continuousAt.mpr fun t => (dChirp b c t).continuousAt

/-- Single-particle eigenvalue equation (3.2). -/
public theorem chirp_eigenvalue (b c t : ℝ) :
    -I * deriv (chirp b c) t - ↑(b * t) * chirp b c t = c * chirp b c t := by
  rw [(dChirp b c t).deriv, ofReal_add]
  linear_combination -((↑(b * t) + c : ℂ) * chirp b c t) * I_sq

/-- Reproducing the two-particle phase on the diagonal after a bra is
inserted gives the correct two labels and both normalization factors. -/
public theorem diagonal_projection (b c a d t : ℝ) :
    conj (chirp a d t) * chirp b c t =
      (Real.sqrt (2 * π) : ℂ)⁻¹ * chirp (b - a) (c - d) t := by
  simp only [chirp, map_mul, map_inv₀, conj_ofReal, ← exp_conj, conj_I]
  rw [mul_mul_mul_comm, ← exp_add, ← mul_assoc]
  congr 2
  push_cast
  ring

/-- Equations (3.7), (B6) as a weak integral identity. The test function
belongs to the remaining particle. Both integrands are integrable. -/
public theorem continuous_projection_eqB6 (b c a d : ℝ) (g : ℝ → ℂ)
    (hg : Continuous g) (hc : HasCompactSupport g) :
    Integrable (fun t => conj (chirp a d t) * chirp b c t * g t) ∧
    Integrable (fun t => chirp (b - a) (c - d) t * g t) ∧
    (∫ t, conj (chirp a d t) * chirp b c t * g t) =
      (Real.sqrt (2 * π) : ℂ)⁻¹ * ∫ t, chirp (b - a) (c - d) t * g t := by
  have hi : Integrable (chirp (b - a) (c - d) * g) :=
    ((chirpCont _ _).mul hg).integrable_of_hasCompactSupport hc.mul_left
  simp only [diagonal_projection, mul_assoc]
  exact ⟨hi.const_mul _, hi, integral_const_mul _ _⟩

/-- Equation (3.6). The common generalized eigenstate acts on g, the
diagonal restriction of any compactly supported C¹ test function. -/
public theorem common_eigenstate_eq36 (a d b c : ℝ) (h : a + d = b)
    (g : ℝ → ℂ) (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ t, chirp b c t * (I * deriv g t - ↑(a * t + d * t) * g t)) =
      c * ∫ t, chirp b c t * g t := by
  let u := chirp b c
  let u' := fun t : ℝ => I * ↑(b * t + c) * u t
  have hu : Continuous u := chirpCont _ _
  have hu' : Continuous u' := by unfold u'; fun_prop
  have hi : Integrable (u * g) :=
    (hu.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hi' : Integrable (u' * g) :=
    (hu'.mul hg.continuous).integrable_of_hasCompactSupport hc.mul_left
  have hj : Integrable (u * deriv g) :=
    (hu.mul (hg.continuous_deriv le_rfl)).integrable_of_hasCompactSupport hc.deriv.mul_left
  have hp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => dChirp b c t) (fun t _ => ((hg.differentiable one_ne_zero) t).hasDerivAt)
    hj hi' hi
  change (∫ t, u t * deriv g t) = -∫ t, u' t * g t at hp
  change Integrable (fun t => u t * deriv g t) at hj
  change Integrable (fun t => u' t * g t) at hi'
  change Integrable (fun t => u t * g t) at hi
  have hz : (∫ t, I * (u t * deriv g t + u' t * g t)) = 0 := by
    rw [integral_const_mul, integral_add hj hi', hp, neg_add_cancel, mul_zero]
  have he (t : ℝ) : chirp b c t * (I * deriv g t - ↑(a * t + d * t) * g t) =
      I * (u t * deriv g t + u' t * g t) + c * (u t * g t) := by
    rw [← add_mul, h]
    unfold u' u
    rw [ofReal_add]
    linear_combination -((↑(b * t) + c : ℂ) * chirp b c t * g t) * I_sq
  simp_rw [he]
  have hsum : Integrable (fun t => u t * deriv g t + u' t * g t) := hj.add hi'
  rw [integral_add (hsum.const_mul I) (hi.const_mul (c : ℂ)), hz, zero_add,
    integral_const_mul]

/-- Restriction of a joint differential observable to a line
(x+t,y+t), with either choice of the two slopes. -/
public noncomputable def joint (a d x y : ℝ) (g : ℝ → ℂ) (t : ℝ) : ℂ :=
  -I * deriv g t - ↑(a * (x + t) + d * (y + t)) * g t

private lemma dJoint (a d x y : ℝ) (g : ℝ → ℂ) (t : ℝ)
    (h1 : DifferentiableAt ℝ g t) (h2 : DifferentiableAt ℝ (deriv g) t) :
    deriv (joint a d x y g) t = -I * deriv (deriv g) t -
      (↑(a + d) * g t + ↑(a * (x + t) + d * (y + t)) * deriv g t) := by
  have hp : HasDerivAt (fun s => a * (x + s) + d * (y + s)) (a + d) t := by
    simpa using! (((hasDerivAt_id' t).const_add x).const_mul a).add
      (((hasDerivAt_id' t).const_add y).const_mul d)
  exact ((h2.hasDerivAt.const_mul (-I)).sub (hp.ofReal_comp.mul h1.hasDerivAt)).deriv

/-- Commutation in (3.6), on all lines and at all points where the
first and second directional derivatives exist. -/
public theorem joint_commute_eq36 (a d a' d' x y : ℝ) (h : a + d = a' + d')
    (g : ℝ → ℂ) (t : ℝ) (h1 : DifferentiableAt ℝ g t)
    (h2 : DifferentiableAt ℝ (deriv g) t) :
    joint a d x y (joint a' d' x y g) t = joint a' d' x y (joint a d x y g) t := by
  conv_lhs => rw [joint]
  conv_rhs => rw [joint]
  rw [dJoint _ _ _ _ _ _ h1 h2,
    dJoint _ _ _ _ _ _ h1 h2, h]
  unfold joint
  ring

end QatlibQuantumMeasurement.Papers.PartialMUB08
