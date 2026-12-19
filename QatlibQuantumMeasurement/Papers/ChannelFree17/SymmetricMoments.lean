module

public import QatlibQuantumMeasurement.Papers.ChrRenner12.QRepresentation
public import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# The universal-fidelity characterization after Eq. (7)

For the matched product measurement identified by the average-fidelity
argument the fidelity at a pure input is a diagonal power expectation.
The Q-representation theorem therefore gives necessity directly from
the scalar fidelity on identical copies. No universality on arbitrary
symmetric inputs is needed.
-/

open scoped ComplexConjugate InnerProductSpace
open InnerProductSpace
open QatlibQuantumMeasurement.Papers.ChrRenner12

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

noncomputable section

variable {ι J : Type*} [Fintype ι] [Fintype J]

/-- Dimension factor of Eq. (4) in ambient dimension d. -/
def copyDim (m d : ℕ) : ℝ := Nat.choose (m+d-1) m

/-- Weighted moment of a finite ensemble on the symmetric tensor power. -/
def powerMoment (m : ℕ) (w : J → ℝ) (v : J → EuclideanSpace ℂ ι) :
    Module.End ℂ (symmetricPower m ι) :=
  ∑ j, (w j : ℂ) • (rankOne ℂ (coherent m (v j)) (coherent m (v j))).toLinearMap

/-- Eq. (4), with the identity acting only on the symmetric power. -/
def isCSS (m : ℕ) (w : J → ℝ) (v : J → EuclideanSpace ℂ ι) : Prop :=
  powerMoment m w v = ((copyDim m (Fintype.card ι))⁻¹:ℂ) • LinearMap.id

/-- The overlap on identical-copy inputs. -/
theorem power_inner (m : ℕ) (x y : EuclideanSpace ℂ ι) :
    ⟪coherent m x, coherent m y⟫_ℂ = ⟪x,y⟫_ℂ ^ m := by
  rw [Submodule.coe_inner]
  have h := Fintype.prod_sum (κ := fun _ : Fin m => ι)
    (fun _ i => y i * conj (x i))
  simpa only [coherent, tensorPower, PiLp.inner_apply, RCLike.inner_apply, PiLp.toLp_apply,
    Finset.prod_mul_distrib, map_prod, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin] using! h.symm

theorem power_moment_eval (m : ℕ) (w : J → ℝ) (v : J → EuclideanSpace ℂ ι)
    (x : EuclideanSpace ℂ ι) :
    ⟪coherent m x, powerMoment m w v (coherent m x)⟫_ℂ =
      ((∑ j, w j * (‖⟪v j,x⟫_ℂ‖ ^ 2)^m : ℝ) : ℂ) := by
  simp only [powerMoment, LinearMap.sum_apply, LinearMap.smul_apply, inner_sum,
    ContinuousLinearMap.coe_coe, rankOne_apply, power_inner, Complex.ofReal_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h := inner_smul_right (coherent m x) (⟪v j,x⟫_ℂ ^ m • coherent m (v j)) (w j:ℂ)
  refine h.trans ?_
  rw [inner_smul_right (coherent m x) (coherent m (v j)) (⟪v j,x⟫_ℂ ^ m), power_inner, ← inner_conj_symm x (v j),
    ← mul_pow, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Complex.ofReal_mul, Complex.ofReal_pow]
  push_cast
  rfl

/-- Complete test of a copy moment by pure inputs in any finite dimension. -/
theorem css_iff_diagonal [Nonempty ι] (m : ℕ) (w : J → ℝ) (v : J → EuclideanSpace ℂ ι) :
    isCSS m w v ↔ ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ∑ j, w j * (‖⟪v j,x⟫_ℂ‖ ^ 2)^m = (copyDim m (Fintype.card ι))⁻¹ := by
  let D := copyDim m (Fintype.card ι)
  have h (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) :
      ⟪coherent m x, (((D:ℂ)⁻¹ • (LinearMap.id : Module.End ℂ (symmetricPower m ι))) (coherent m x))⟫_ℂ = (D:ℂ)⁻¹ := by
    rw [LinearMap.smul_apply, LinearMap.id_apply, inner_smul_right (coherent m x) (coherent m x) ((D:ℂ)⁻¹), power_inner, inner_self_eq_norm_sq_to_K, hx]
    simp
  constructor
  · intro he x hx
    apply Complex.ofReal_injective
    rw [← power_moment_eval, he, Complex.ofReal_inv]
    exact h x hx
  · intro he
    apply q_representation_unique
    intro x hx
    rw [power_moment_eval, he x hx, Complex.ofReal_inv]
    exact (h x hx).symm

/-- The matched probabilities on m copies, followed by the one-site
pure-state fidelity of the reported guess. -/
def matchedFidelity (m : ℕ) (w : J → ℝ) (v : J → EuclideanSpace ℂ ι)
    (x : EuclideanSpace ℂ ι) : ℝ :=
  ∑ j, (copyDim m (Fintype.card ι) * w j * (‖⟪v j,x⟫_ℂ‖ ^ 2)^m) * ‖⟪v j,x⟫_ℂ‖ ^ 2

theorem copy_ratio (m d : ℕ) (hd : 0 < d) :
    copyDim m d * (copyDim (m+1) d)⁻¹ = (m+1:ℝ)/(m+d) := by
  have he := Nat.add_one_mul_choose_eq (m+d-1) m
  rw [show m+d-1+1 = m+d by omega] at he
  have hc : 0 < (Nat.choose (m+d) (m+1) : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
  unfold copyDim
  rw [show m+1+d-1 = m+d by omega]
  field_simp
  have h : ((m:ℝ)+d) * (Nat.choose (m+d-1) m:ℝ) =
      (Nat.choose (m+d) (m+1):ℝ) * (m+1:ℝ) := by exact_mod_cast he
  linear_combination h

/-- Theorem after (7), universal part for matched product effects. -/
theorem universal_iff_css [Nonempty ι] (m : ℕ) (w : J → ℝ)
    (v : J → EuclideanSpace ℂ ι) :
    (∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      matchedFidelity m w v x = (m+1:ℝ)/(m+Fintype.card ι)) ↔ isCSS (m+1) w v := by
  rw [css_iff_diagonal]
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hD : 0 < copyDim m (Fintype.card ι) := by
    unfold copyDim
    exact_mod_cast Nat.choose_pos (by omega)
  have hf (x : EuclideanSpace ℂ ι) : matchedFidelity m w v x =
      copyDim m (Fintype.card ι) * ∑ j, w j * (‖⟪v j,x⟫_ℂ‖^2)^(m+1) := by
    simp only [matchedFidelity, Finset.mul_sum, pow_succ, mul_assoc]
  simp_rw [hf, ← copy_ratio m _ hd, mul_right_inj' hD.ne']

end
end QatlibQuantumMeasurement.Papers.ChannelFree17
