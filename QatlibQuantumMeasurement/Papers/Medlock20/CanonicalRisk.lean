module

public import QatlibQuantumMeasurement.Papers.Medlock20.FrameInverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! ## Equation (5.8) with the diagonal approximation of §5.1 -/

@[expose] public section
open RealInnerProductSpace
namespace QatlibQuantumMeasurement.Papers.Medlock20

variable {J Ω V : Type*} [Fintype J] [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Equation (5.5) for any dual of the centered measurement frame. -/
theorem reconstruction_error {Q R : J → V}
    (hd : ∀ v, synthesis R (analysis Q v) = v) (x : V) (e : J → ℝ) :
    synthesis R (analysis Q x + e) - x = synthesis R e := by
  have h : synthesis R (analysis Q x + e) = synthesis R (analysis Q x) + synthesis R e := by
    simp [synthesis,add_smul,Finset.sum_add_distrib]
  rw [h,hd,add_sub_cancel_left]

/-- The diagonal covariance hypothesis used to model (5.8) is explicit.
The result does not assert independent frequency errors. -/
theorem canonical_risk [Fintype Ω] [DecidableEq J]
    (w : Ω → ℝ) (e : Ω → J → ℝ) (p τ : J → ℝ) (Q : J → V) (a N L : ℝ)
    (ha : a ≠ 0) (hQ : ∀ i, ‖Q i‖^2 = a^2)
    (he : ∀ i j, (∑ x, w x * (e x i * e x j)) =
      if i=j then p i * (1-p i) / (L*τ i) else 0) :
    let M := (Fintype.card J : ℝ)
    let T := fun i => (N / (M*a^2)) • Q i
    (∑ x, w x * ‖synthesis T (e x)‖^2) =
      N^2 / (L*M^2*a^2) * ∑ i, p i * (1-p i) / τ i := by
  intro M T
  have hnorm (x) :
      ‖synthesis T (e x)‖^2 = ∑ i, ∑ j, (e x i * e x j) * ⟪T i,T j⟫ := by
    rw [← real_inner_self_eq_norm_sq, synthesis, sum_inner]
    exact Finset.sum_congr rfl fun i _ => by
      rw [inner_sum]
      exact Finset.sum_congr rfl fun j _ => by
        rw [real_inner_smul_left,real_inner_smul_right]
        ring
  simp_rw [hnorm,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  simp only [← mul_assoc] at he
  simp only [← mul_assoc, ← Finset.sum_mul,he,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true,T,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,hQ]
  by_cases hL : L = 0
  · simp [hL]
  by_cases hM : M = 0
  · simp [hM]
  by_cases ht : τ i = 0
  · simp [ht]
  field_simp

end QatlibQuantumMeasurement.Papers.Medlock20
