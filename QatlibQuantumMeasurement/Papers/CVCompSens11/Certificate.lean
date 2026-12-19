module

public import QatlibQuantumMeasurement.Concepts.MoorePenrose
public import QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing

/-!
# Certifying the candidate of Section 4.1

Use the range of the sampling operator as required by (11) and (61).
Instead of the first inequality of (7), compare the two quadratic
energies on the kernel. This works for nonorthogonal samples as well.
-/

open QatlibQuantumMeasurement.Concepts.MoorePenrose
open scoped RealInnerProductSpace

namespace QatlibQuantumMeasurement.Papers.CVCompSens11

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Equation (61). The certificate has the required tangent projection
whenever the sign belongs to the compressed range. -/
public theorem candidate [FiniteDimensional ℝ E] (R P : E →ₗ[ℝ] E) (sgn : E)
    (h : sgn ∈ LinearMap.range (P.comp (R.comp P))) :
    let Y := R (P (pinv (P.comp (R.comp P)) sgn))
    Y ∈ LinearMap.range R ∧ P Y = sgn := by
  refine ⟨⟨_,rfl⟩,?_⟩
  exact (comp_pinv_apply _ _).trans (Submodule.starProjection_eq_self_iff.mpr h)

/-- The trace-norm conclusion of (5) in the Hilbert space of Hermitian
matrices. The assumptions are the two sampling energy bounds,
the pinching estimate (10) and the Holder bounds for the two dual
blocks. The strict conclusion includes purely off-tangent changes. -/
public theorem certify {n m : ℝ} (hn : 0<n) (hm : 1≤m)
    (R P : E →ₗ[ℝ] E) (hs : ∀ v w, ⟪R v,w⟫ = ⟪v,R w⟫)
    (Y sgn ρ : E) (hY : Y ∈ LinearMap.range R) (cost : E → ℝ) (c : Cert)
    (hc : c.c3<1) (h2 : c.c2<1) (h5 : thm1Condition n m c)
    (ht : ∀ v, (1-c.c3)*‖P v‖^2 ≤ ⟪P v,R (P v)⟫)
    (hu : ∀ v, ⟪v,R v⟫ ≤ n^2*‖v‖^2)
    (hp : ∀ v, cost ρ + ⟪sgn,P v⟫ + cost (v-P v) ≤ cost (ρ+v))
    (h1 : ∀ v, ⟪Y-sgn,P v⟫ ≤ c.c1*‖P v‖)
    (hd : ∀ v, ⟪Y,v-P v⟫ ≤ c.c2*cost (v-P v))
    (hf : ∀ v, ‖v‖ ≤ cost v)
    (σ : E) (he : R σ = R ρ) (hne : σ ≠ ρ) :
    cost ρ < cost σ := by
  let v := σ-ρ
  let a := P v
  let b := v-a
  have hv : R v = 0 := by simp [v,he]
  have hb : R b = -R a := by rw [show b=v-a by rfl,map_sub,hv,zero_sub]
  have hg : ⟪a,R a⟫ = ⟪b,R b⟫ := by
    rw [hb,inner_neg_right,show b=v-a by rfl,inner_sub_left,← hs v,hv,inner_zero_left]
    abel
  have hq : (1-c.c3)*‖a‖^2 ≤ n^2*‖b‖^2 := (ht v).trans (hg.le.trans (hu b))
  have hk : thm1Threshold n m c * ‖a‖ ≤ ‖b‖ := by
    have hm' : 0<m := by linarith
    have hsqrt := Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hc.le) hm'.le)
    have hx : (thm1Threshold n m c * ‖a‖)^2 ≤ ‖b‖^2 := by
      rw [thm1Threshold,mul_pow,mul_pow,hsqrt]
      field_simp
      nlinarith [mul_le_mul_of_nonneg_left hm (show 0≤n^2*‖b‖^2 by positivity)]
    exact le_of_sq_le_sq hx (norm_nonneg _)
  have hg' : 0 < (1-c.c2)*‖b‖ - c.c1*‖a‖ := by
    by_cases ha : a=0
    · have hn' : b ≠ 0 := by simp [b,ha,v,sub_eq_zero,hne]
      rw [ha,norm_zero,mul_zero,sub_zero]
      exact mul_pos (sub_pos.mpr h2) (norm_pos_iff.mpr hn')
    exact sub_pos.mpr <| thm1_pair_gap (norm_pos_iff.mpr ha) h2.le (thm1Condition_c1_lt _ _ _ h5) hk
  have hy : ⟪Y,v⟫ = 0 := by
    obtain ⟨x,rfl⟩ := hY
    rw [hs,hv,inner_zero_right]
  have hp' : cost ρ + ⟪sgn,a⟫ + cost b ≤ cost σ := by
    conv_rhs => rw [show σ=ρ+v by unfold v;abel]
    exact hp v
  have hy' : ⟪Y,a⟫+⟪Y,b⟫ = 0 := by rw [← inner_add_right,show a+b=v by unfold b;abel,hy]
  have h1' : ⟪Y-sgn,a⟫ ≤ c.c1*‖a‖ := h1 v
  rw [inner_sub_left] at h1'
  have hd' : ⟪Y,b⟫ ≤ c.c2*cost b := hd v
  linarith [mul_le_mul_of_nonneg_left (hf b) (sub_nonneg.mpr h2.le)]

end QatlibQuantumMeasurement.Papers.CVCompSens11
