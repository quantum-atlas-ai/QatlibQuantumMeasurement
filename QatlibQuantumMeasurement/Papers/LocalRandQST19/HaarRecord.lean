module

public import QatlibQuantumMeasurement.Papers.LocalRandQST19.Separation
public import QatlibQuantumMeasurement.Papers.RandUnitary09.HaarAnalytic
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! ## Independent controls in the proof on p. 6

The law of a row need not be Lebesgue measure on a vector space.
The determinant is analytic in the controls. Starting at a nonsingular
record, randomize one unitary at a time using Haar translation.
-/

open MeasureTheory MeasureTheory.Measure Matrix Filter
open scoped Matrix.Norms.L2Operator
open QatlibQuantumMeasurement.Papers.RandUnitary09

namespace QatlibQuantumMeasurement.Papers.LocalRandQST19

variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
private theorem analytic_det (O : M) (B : ι → M) (a : ι → M) :
    AnalyticAt ℝ (fun x => (observabilityMatrix x O B).det) a := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  let L := (traceLinearMap (Fin d) ℝ ℂ).toContinuousLinearMap
  have h : AnalyticAt ℝ (fun x : ι → M => x (σ j)) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => M) (σ j)).analyticAt _
  have hs : AnalyticAt ℝ (fun x : ι → M => (x (σ j))ᴴ) a :=
    ((starL ℝ : M ≃L[ℝ] M).analyticAt _).comp h
  exact (L.analyticAt _).comp (((hs.mul analyticAt_const).mul h).mul analyticAt_const)

variable [MeasurableSpace (unitary (Matrix (Fin d) (Fin d) ℂ))] [BorelSpace (unitary (Matrix (Fin d) (Fin d) ℂ))]
  (μ : Measure (unitary (Matrix (Fin d) (Fin d) ℂ))) [IsHaarMeasure μ] [IsProbabilityMeasure μ]

private theorem product_test (f : (ι → M) → ℂ) (hf : ∀ a, AnalyticAt ℝ f a) (v : ι → G)
    (hv : f (fun i => (v i : M)) ≠ 0) :
    ∀ᵐ (g : ι → G) ∂(Measure.pi (fun _ : ι => μ)), f (fun i => (g i : M)) ≠ 0 := by
  let ν := Measure.pi (fun _ : ι => μ)
  let p (s : Finset ι) (g : ι → G) := f (fun i => if i ∈ s then (g i : M) else v i) ≠ 0
  suffices h : ∀ s : Finset ι, ∀ᵐ g ∂ν, p s g by simpa [ν,p] using h Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ae_of_all _ fun g => by simpa [p] using hv
  | @insert i s hi ih =>
    let L (u : G) (j : ι) := if j = i then u else (1 : G)
    have hP : MeasurableSet {x : (ι → G) × G | p (insert i s) (L x.2 * x.1)} := by
      have hc : Continuous f := continuous_iff_continuousAt.mpr fun a => (hf a).continuousAt
      suffices h : Continuous (fun x : (ι → G) × G => f (fun j =>
          if j ∈ insert i s then ((L x.2 * x.1) j : M) else v j)) from
        (measurableSet_eq_fun h.measurable measurable_const).compl
      refine hc.comp (continuous_pi fun j => ?_)
      by_cases hji : j = i
      · subst j
        simp [L]
        fun_prop
      by_cases hj : j ∈ insert i s <;> simp [L,hji,hj] <;> fun_prop
    have step : ∀ᵐ g ∂ν, ∀ᵐ u ∂μ, p (insert i s) (L u * g) := by
      filter_upwards [ih] with g hg
      let F (a : M) (j : ι) := if j = i then a*(g j : M)
        else if j ∈ s then (g j : M) else (v j : M)
      have ha (a : M) : AnalyticAt ℝ (f ∘ F) a := by
        apply (hf _).comp
        unfold F
        refine AnalyticAt.pi (f := fun j a => if j = i then a * (g j : M)
          else if j ∈ s then (g j : M) else (v j : M)) ?_
        intro j
        by_cases hj : j = i
        · simp only [hj,ite_true]
          exact analyticAt_id.mul analyticAt_const
        simp only [hj,ite_false]
        exact analyticAt_const
      have hn : (f ∘ F) (↑(v i * (g i)⁻¹) : M) ≠ 0 := by
        have h : F (↑(v i * (g i)⁻¹) : M) =
            fun j => if j ∈ s then (g j : M) else v j := by
          funext j
          by_cases hj : j = i
          · subst j
            simp [F,hi,Matrix.mul_assoc]
          simp [F,hj]
        simpa only [Function.comp_apply,h] using hg
      filter_upwards [haar_analytic_ne_zero μ _ ha _ hn] with u hu
      have h : F u = fun j => if j ∈ insert i s then ((L u * g) j : M) else v j := by
        funext j
        by_cases hj : j = i
        · subst j
          simp [F,L]
        simp [F,L,hj]
      simpa only [Function.comp_apply,h] using hu
    rw [ae_ae_comm hP] at step
    obtain ⟨u,hu⟩ := step.exists
    exact (eventually_mul_left_iff ν (L u) (p := p (insert i s))).mp hu

/-- The determinant test for an independent Haar measurement record. -/
public theorem haar_record (O : M) (B : ι → M) (v : ι → G)
    (hv : (observabilityMatrix (fun i => v i) O B).det ≠ 0) :
    ∀ᵐ (g : ι → G) ∂(Measure.pi (fun _ : ι => μ)),
      (observabilityMatrix (fun i => g i) O B).det ≠ 0 :=
  product_test μ _ (analytic_det O B) v hv

/-- Theorem on p. 2 for a nonzero traceless observable. The product measure
is precisely the independent Haar assumption in the supplemental proof. Use a
full basis, indexed by d²−1 labels, to recover all states.
Equation (3) and the full-rank inverse then recover every Bloch vector. -/
public theorem independent_control [NeZero d] (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) (B : ι → M) (hb : ∀ i, (B i).trace = 0)
    (hg : ∀ i j, (B i * B j).trace = if i = j then 1 else 0) :
    ∀ᵐ (g : ι → G) ∂(Measure.pi (fun _ : ι => μ)),
      (observabilityMatrix (fun i => g i) O B).det ≠ 0 := by
  obtain ⟨v,hv⟩ := nonsingular_record O ho ht hn B hb hg
  exact haar_record μ O B v hv

end QatlibQuantumMeasurement.Papers.LocalRandQST19
