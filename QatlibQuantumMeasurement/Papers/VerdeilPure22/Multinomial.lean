module

public import Mathlib.Probability.CentralLimitTheorem
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.CramerWold
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Tactic.Ring

/-! ## Appendix A, Gaussian law for the frequency error

The vector of centered counts is divided by the square root of the
sample size. Singular covariance is allowed, including zero entries of p.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter RealInnerProductSpace Matrix

namespace QatlibQuantumMeasurement.Papers.VerdeilPure22
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def covMat (p : ι → ℝ) : Matrix ι ι ℝ := diagonal p - vecMulVec p p

private theorem cov_apply (p w : ι → ℝ) (i : ι) :
    (covMat p *ᵥ w) i = p i * w i - p i * (p ⬝ᵥ w) := by
  rw [covMat, sub_mulVec, Pi.sub_apply, mulVec_diagonal, vecMulVec_mulVec]
  rfl

variable [MeasurableSpace ι] [MeasurableSingletonClass ι]
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Z : Ω → ι} {p : ι → ℝ}

omit [DecidableEq ι] in
private theorem bounded (Z : Ω → ι) (h : Measurable Z) (w : ι → ℝ) :
    MemLp (w ∘ Z) 2 P := by
  refine MemLp.of_bound ((measurable_of_finite w).comp h).aestronglyMeasurable
    (∑ i, ‖w i‖) (ae_of_all _ fun x => ?_)
  exact Finset.single_le_sum (f := fun i => ‖w i‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ (Z x))

omit [DecidableEq ι] in
private theorem average (h : Measurable Z) (hp : ∀ i, (P.map Z).real {i} = p i) (w : ι → ℝ) :
    (∫ x, w (Z x) ∂P) = p ⬝ᵥ w := by
  rw [← integral_map h.aemeasurable (measurable_of_finite w).aestronglyMeasurable]
  have hi : Integrable w (P.map Z) :=
    (bounded (P := P.map Z) id measurable_id w).integrable (by norm_num)
  rw [integral_fintype hi]
  simp [hp, dotProduct]

private theorem spread (h : Measurable Z) (hp : ∀ i, (P.map Z).real {i} = p i) (w : ι → ℝ) :
    Var[w ∘ Z; P] = w ⬝ᵥ covMat p *ᵥ w := by
  rw [variance_eq_sub (bounded Z h w)]
  change (∫ x, (w (Z x))^2 ∂P) - (∫ x, w (Z x) ∂P)^2 = _
  rw [average h hp (fun i => w i ^ 2), average h hp w]
  simp only [dotProduct, cov_apply, mul_sub, Finset.sum_sub_distrib]
  congr 1
  · exact Finset.sum_congr rfl fun _ _ => by ring
  · simp only [← mul_assoc, ← Finset.sum_mul]
    rw [show (∑ i, w i * p i) = ∑ i, p i * w i from Finset.sum_congr rfl
      fun _ _ => mul_comm _ _, sq]

omit [MeasurableSpace ι] [MeasurableSingletonClass ι] in
private theorem normal_projection {S : Matrix ι ι ℝ} (hs : S.PosSemidef)
    (t : EuclideanSpace ℝ ι) :
    HasLaw (fun x => ⟪x,t⟫) (gaussianReal 0 (t.ofLp ⬝ᵥ S *ᵥ t.ofLp).toNNReal)
      (multivariateGaussian 0 S) := by
  refine ⟨by fun_prop, ?_⟩
  have eq : (fun x => ⟪x,t⟫) = ⇑(innerSL ℝ t) := funext fun _ => real_inner_comm _ _
  rw [eq, IsGaussian.map_eq_gaussianReal, ContinuousLinearMap.integral_comp_id_comm
      IsGaussian.integrable_id, integral_id_multivariateGaussian, map_zero,
      ← covarianceBilin_multivariateGaussian hs, covarianceBilin_apply_eq_cov
        IsGaussian.memLp_two_id, covariance_self (by fun_prop)]
  <;> rfl

/-- Centered counts, equal to √N times the empirical error for N positive. -/
def fluctuations (Z : ℕ → Ω → ι) (p : ι → ℝ) (N : ℕ) (x : Ω) : EuclideanSpace ℝ ι :=
  (Real.sqrt N)⁻¹ • ((∑ k ∈ Finset.range N, EuclideanSpace.single (Z k x) (1 : ℝ)) -
    (N : ℝ) • WithLp.toLp 2 p)

/-- Joint convergence, without deleting a component for the limit law. -/
theorem gaussian_error {X : ℕ → Ω → ι}
    (hm : ∀ k, Measurable (X k)) (hi : iIndepFun X P)
    (hd : ∀ k, IdentDistrib (X k) (X 0) P P)
    (hp : ∀ i, (P.map (X 0)).real {i} = p i) :
    TendstoInDistribution (fluctuations X p) atTop id (fun _ => P)
      (multivariateGaussian 0 (covMat p)) := by
  have hs : (covMat p).PosSemidef := by
    apply PosSemidef.of_dotProduct_mulVec_nonneg
    · apply IsHermitian.ext
      intro i j
      by_cases h : i = j
      · subst j
        simp
      simp [covMat, h, Ne.symm h, diagonal, vecMulVec, mul_comm]
    intro w
    rw [star_trivial, ← spread (hm 0) hp w]
    exact variance_nonneg _ _
  have hm' (n : ℕ) : AEMeasurable (fluctuations X p n) P := by
    have hk (k : ℕ) : Measurable (fun x => EuclideanSpace.single (X k x) (1 : ℝ)) :=
      (measurable_of_finite (fun i : ι => EuclideanSpace.single i (1 : ℝ))).comp (hm k)
    unfold fluctuations
    fun_prop
  refine (tendstoInDistribution_iff_tendstoInDistribution_inner
    aemeasurable_id hm').mpr fun t => ?_
  have hl := normal_projection hs t
  rw [← spread (hm 0) hp] at hl
  have clt := tendstoInDistribution_inv_sqrt_mul_sum_sub
    (X := fun k => t.ofLp ∘ X k) hl (bounded _ (hm 0) _)
    (hi.comp (fun _ => t.ofLp) (fun _ => measurable_of_finite _))
    (fun k => (hd k).comp (measurable_of_finite t.ofLp))
  have hproj (n : ℕ) (ω : Ω) :
      ⟪fluctuations X p n ω,t⟫ = (Real.sqrt n)⁻¹ *
        ((∑ k ∈ Finset.range n, t (X k ω)) - n * (∫ x, t (X 0 x) ∂P)) := by
    rw [average (hm 0) hp t.ofLp]
    simp only [fluctuations, real_inner_smul_left, inner_sub_left, sum_inner]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  simp_rw [hproj]
  exact clt

section
omit [MeasurableSpace ι] [MeasurableSingletonClass ι]

/-- The last coordinate has probability q. -/
def precisionMat (p : ι → ℝ) (q : ℝ) : Matrix ι ι ℝ :=
  diagonal (fun i => (p i)⁻¹) + of (fun _ _ => q⁻¹)

private theorem apply_precision (p : ι → ℝ) (q : ℝ) (w : ι → ℝ) (i : ι) :
    (precisionMat p q *ᵥ w) i = w i / p i + (∑ j, w j) / q := by
  rw [precisionMat, add_mulVec, Pi.add_apply, mulVec_diagonal]
  simp [mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum]

/-- Equation (A1) for the reduced covariance, also valid for (A3). -/
theorem reduced_inverse (p : ι → ℝ) (q : ℝ) (hn : (∑ i, p i) + q = 1)
    (hp : ∀ i, p i ≠ 0) (hq : q ≠ 0) : covMat p * precisionMat p q = 1 := by
  apply mulVec_injective
  funext w i
  rw [← mulVec_mulVec, one_mulVec, cov_apply]
  have hm : p ⬝ᵥ (precisionMat p q *ᵥ w) = (∑ j, w j) / q := by
    simp only [dotProduct, apply_precision, mul_add, Finset.sum_add_distrib,
      mul_div_cancel₀ _ (hp _), ← Finset.sum_mul, show (∑ j, p j) = 1-q by linarith]
    field_simp
    ring
  rw [hm, apply_precision, mul_add, mul_div_cancel₀ _ (hp i)]
  ring

omit [DecidableEq ι] in
/-- The smoothing in (A2) supplies all positivity conditions, even for
an outcome never observed. -/
theorem smoothing (c : ι → ℝ) (b : ℝ) (hc : ∀ i, 0 ≤ c i) (hb : 0 ≤ b) :
    let total := (∑ i, c i) + b + 5 * (Fintype.card ι + (1:ℝ))
    let p := fun i => (c i + 5) / total
    let q := (b + 5) / total
    (∀ i, 0 < p i) ∧ 0 < q ∧ (∑ i, p i) + q = 1 := by
  intro total p q
  have ht : 0 < total := by
    have hs := Finset.sum_nonneg (s := Finset.univ) (fun i _ => hc i)
    unfold total
    positivity
  refine ⟨fun i => div_pos (by linarith [hc i]) ht, div_pos (by linarith) ht, ?_⟩
  simp only [p, q, ← Finset.sum_div, ← add_div, div_eq_iff ht.ne', Finset.sum_add_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, total]
  ring

/-- Equations (A4)–(A7), adding independent settings with residuals
computed using the original empirical proportions. -/
theorem weighted_residuals {α : Type*} [Fintype α] (N : ℝ)
    (p e : α → ι → ℝ) (q b : α → ℝ) (hz : ∀ a, (∑ i, e a i) + b a = 0) :
    (∑ a, N * (e a ⬝ᵥ precisionMat (p a) (q a) *ᵥ e a)) =
      N * ∑ a, ((∑ i, (e a i)^2 / p a i) + (b a)^2 / q a) := by
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => congrArg (N * ·) ?_
  simp only [dotProduct, apply_precision, mul_add, Finset.sum_add_distrib,
    show (∑ i, e a i) = -(b a) by linarith [hz a], ← mul_div_assoc, sq]
  rw [← Finset.sum_div, ← Finset.sum_mul, show (∑ i, e a i) = -(b a) by linarith [hz a], neg_mul_neg]

end
end
end QatlibQuantumMeasurement.Papers.VerdeilPure22
