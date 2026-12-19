module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import QatlibQuantumMeasurement.Papers.ChrRenner12.QRepresentation

@[expose] public section

/-!
# Christandl and Renner, Supplement, Theorem 3, existence

For any full-support finite measure on the unit sphere the projector integral
has an inverse on weights chosen from the space of Q-functions. This yields a
continuous phase-invariant P-representative for the invariant measure. The
identification of the harmonic degrees is a separate part of the theorem.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open MeasureTheory InnerProductSpace

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]

private def tracePairing (A : E →L[ℂ] E) : (E →L[ℂ] E) →L[ℂ] ℂ :=
  let e := stdOrthonormalBasis ℂ E
  ∑ i, (innerSL ℂ (A (e i))).comp (ContinuousLinearMap.apply ℂ E (e i))

private theorem projector_pairing (A : E →L[ℂ] E) (v : E) :
    tracePairing A (rankOne ℂ v v) = conj ⟪v, A v⟫_ℂ := by
  let e := stdOrthonormalBasis ℂ E
  unfold tracePairing
  rw [sum_apply, inner_conj_symm]
  have h := congrArg (fun w => ⟪A w, v⟫_ℂ) (e.sum_repr' v)
  simpa only [map_sum, map_smul, sum_inner, inner_smul_left, inner_conj_symm,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply, smul_eq_mul,
    rankOne_apply, inner_smul_right] using! h

private theorem invert_frame {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (v : X → E) (hv : Continuous v)
    (hsep : ∀ A : E →L[ℂ] E, (∀ x, ⟪v x, A (v x)⟫_ℂ = 0) → A = 0)
    (B : E →L[ℂ] E) :
    ∃ A : E →L[ℂ] E, (∫ x, ⟪v x, A (v x)⟫_ℂ • rankOne ℂ (v x) (v x) ∂μ) = B := by
  let := FiniteDimensional.complete ℂ E
  let F (A : E →L[ℂ] E) (x : X) := ⟪v x, A (v x)⟫_ℂ • rankOne ℂ (v x) (v x)
  have hi (A : E →L[ℂ] E) : Integrable (F A) μ := by
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    exact (hv.inner (𝕜 := ℂ) (A.continuous.comp hv)).smul
      ((ContinuousLinearMap.smulRightL ℂ E E).continuous₂.comp₂
        ((innerSL ℂ).continuous.comp hv) hv)
  let T : (E →L[ℂ] E) →ₗ[ℂ] (E →L[ℂ] E) := {
    toFun := fun A => ∫ x, F A x ∂μ
    map_add' := fun A C => by
      rw [← integral_add (hi A) (hi C)]
      simp only [F, add_apply, inner_add_right, add_smul]
    map_smul' := fun a A => by
      simp only [F, smul_apply, inner_smul_right, RingHom.id_apply,
        mul_smul, integral_smul] }
  suffices hinj : Function.Injective T from LinearMap.surjective_of_injective hinj B
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro A hA
  let L := tracePairing A
  have hL : ∀ u, L (rankOne ℂ u u) = conj ⟪u, A u⟫_ℂ := projector_pairing A
  have hzero : (∫ x, ‖⟪v x, A (v x)⟫_ℂ‖ ^ 2 ∂μ) = 0 := by
    have h := L.integral_comp_comm (hi A)
    change (∫ x, L (F A x) ∂μ) = L (T A) at h
    simp only [F, map_smul, hL, smul_eq_mul, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      integral_complex_ofReal, hA, map_zero, Complex.ofReal_eq_zero] at h
    exact h
  apply hsep
  intro x
  by_contra hx
  have hc := (hv.inner (𝕜 := ℂ) (A.continuous.comp hv)).norm.pow 2
  exact (hc.integral_pos_of_hasCompactSupport_nonneg_nonzero (μ := μ) (.of_compactSpace _)
    (fun y => sq_nonneg _) (x := x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hx))).ne' hzero

/-- The integral in Theorem 3 in unit-vector coordinates. The weight is itself
a Q-function. Existence holds for any full-support finite measure. -/
public theorem p_representation_exists {ι : Type*} [Fintype ι] [Nonempty ι] (n : ℕ)
    [MeasurableSpace (Metric.sphere (0 : EuclideanSpace ℂ ι) 1)]
    [OpensMeasurableSpace (Metric.sphere (0 : EuclideanSpace ℂ ι) 1)]
    (μ : Measure (Metric.sphere (0 : EuclideanSpace ℂ ι) 1)) [IsFiniteMeasure μ]
    [μ.IsOpenPosMeasure] (B : symmetricPower n ι →L[ℂ] symmetricPower n ι) :
    ∃ A : symmetricPower n ι →L[ℂ] symmetricPower n ι,
      (∫ x, ⟪coherent n x.val, A (coherent n x.val)⟫_ℂ •
        rankOne ℂ (coherent n x.val) (coherent n x.val) ∂μ) = B := by
  let v := fun x : Metric.sphere (0 : EuclideanSpace ℂ ι) 1 => coherent n x.val
  have hv : Continuous v := by
    unfold v coherent tensorPower
    apply Continuous.subtype_mk
    apply (PiLp.continuous_toLp _ _).comp
    apply continuous_pi
    intro i
    apply continuous_finsetProd
    intro k _
    exact (PiLp.continuous_apply _ _ _).comp continuous_subtype_val
  apply invert_frame μ v hv _ B
  intro A hA
  have ht : A.toLinearMap = 0 := by
    apply q_representation_unique
    intro x hx
    simpa only [LinearMap.zero_apply, inner_zero_right] using!
      hA ⟨x, by simpa [Metric.mem_sphere] using hx⟩
  exact ContinuousLinearMap.ext (fun u => LinearMap.congr_fun ht u)

/-- The coefficient test in the proof of Theorem 3. A change of weight has
no effect exactly when it is orthogonal to all Q-functions. To use a
degree cutoff one still needs to identify their harmonic span. -/
public theorem p_representation_kernel {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (v : X → E) (w : X → ℂ)
    (hi : Integrable (fun x => w x • rankOne ℂ (v x) (v x)) μ) :
    (∫ x, w x • rankOne ℂ (v x) (v x) ∂μ) = 0 ↔
      ∀ A : E →L[ℂ] E, (∫ x, w x * conj ⟪v x, A (v x)⟫_ℂ ∂μ) = 0 := by
  let := FiniteDimensional.complete ℂ E
  let B := ∫ x, w x • rankOne ℂ (v x) (v x) ∂μ
  constructor
  · intro h A
    let L := tracePairing A
    have hL : ∀ u, L (rankOne ℂ u u) = conj ⟪u, A u⟫_ℂ := projector_pairing A
    have h' := L.integral_comp_comm hi
    rw [h, map_zero] at h'
    simpa only [map_smul, hL, smul_eq_mul] using h'
  · intro h
    let e := stdOrthonormalBasis ℂ E
    let L := tracePairing B
    have hL : ∀ u, L (rankOne ℂ u u) = conj ⟪u, B u⟫_ℂ := projector_pairing B
    have he : L B = 0 := by
      unfold B
      rw [← L.integral_comp_comm hi]
      simpa only [map_smul, hL, smul_eq_mul] using! h B
    have he' : ∑ i, ‖B (e i)‖ ^ 2 = 0 := by
      have ht : (∑ i, ⟪B (e i), B (e i)⟫_ℂ) = 0 := by
        simpa only [L, tracePairing, sum_apply, ContinuousLinearMap.comp_apply,
          ContinuousLinearMap.apply_apply] using! he
      exact_mod_cast (show ((∑ i, ‖B (e i)‖ ^ 2 : ℝ) : ℂ) = 0 by
        simpa only [inner_self_eq_norm_sq_to_K, Complex.ofReal_sum, Complex.ofReal_pow] using! ht)
    have hz (i) : B (e i) = 0 := by
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖B (e i)‖)).mp he'
        i (Finset.mem_univ _)
      simpa using this
    change B = 0
    apply ContinuousLinearMap.ext
    intro u
    nth_rw 1 [← e.sum_repr' u]
    simp [map_sum, hz]

end QatlibQuantumMeasurement.Papers.ChrRenner12
