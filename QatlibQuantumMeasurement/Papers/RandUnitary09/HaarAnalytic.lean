module

public import Mathlib.Analysis.CStarAlgebra.Unitary.Connected
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Analytic.IsolatedZeros
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Analytic.Linear
public import Mathlib.Analysis.Analytic.Constructions

/-!
# Testing analytic conditions on a Haar unitary

For the saturation assertion following (11) in arXiv:0912.2101v1, it
suffices to find one unitary where the relevant determinant does not
vanish. Translate a Haar sample along any one-parameter subgroup. The
zeros of the resulting scalar function are isolated unless the function
vanishes on the whole path. Two applications of Fubini turn this into
the required null-set statement without a choice of random eigenvectors.
-/

open MeasureTheory MeasureTheory.Measure Filter Complex Unitary selfAdjoint
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M

/-- The principal argument is continuous on the finite spectrum, even
when the spectrum contains −1. This adapts the proof of Mathlib’s
`expUnitary_argSelfAdjoint` to finite dimension. -/
public theorem unitary_argument (u : G) :
    expUnitary (argSelfAdjoint u) = u := by
  apply Subtype.ext
  have hc : ContinuousOn arg (spectrum ℂ (u : M)) :=
    Matrix.finite_spectrum (u : M) |>.continuousOn _
  rw [expUnitary_coe, argSelfAdjoint_coe, ← CFC.exp_eq_normedSpace_exp (𝕜 := ℂ),
    ← cfc_comp_smul .., ← cfc_comp' ..]
  conv_rhs => rw [← cfc_id' ℂ (u : M)]
  congr! 1 with z hz
  have h1 := spectrum.norm_eq_one_of_unitary u.2 hz
  have h0 : z ≠ 0 := norm_ne_zero_iff.mp (h1 ▸ one_ne_zero)
  have ht : I * z.arg = log z :=
    Complex.ext (by simp [log_re, h1]) (by simp [log_im])
  simpa [← exp_eq_exp_ℂ, ht] using exp_log h0

private noncomputable def flow (u : G) (t : ℝ) : G :=
  expUnitary (t • argSelfAdjoint u)

private lemma flow_matrix (u : G) (t : ℝ) :
    (flow u t : M) = NormedSpace.exp (t • (I • (argSelfAdjoint u : M))) := by
  rw [flow, expUnitary_coe]
  congr 1
  exact smul_comm _ _ _

private lemma flow_add_one (u : G) (t : ℝ) :
    flow u (1 + t) = u * flow u t := by
  let +nondep : NormedAlgebra ℚ M := NormedAlgebra.restrictScalars ℚ ℂ M
  have h1 : flow u 1 = u := by simp [flow, unitary_argument]
  conv_rhs => lhs; rw [← h1]
  apply Subtype.ext
  change (flow u (1 + t) : M) = (flow u 1 : M) * (flow u t : M)
  rw [flow_matrix, flow_matrix, flow_matrix, add_smul, one_smul,
    NormedSpace.exp_add_of_commute ((Commute.refl _).smul_right _)]

private lemma flow_analytic (u : G) (t : ℝ) :
    AnalyticAt ℝ (fun s => (flow u s : M)) t := by
  simp_rw [flow_matrix]
  exact (NormedSpace.exp_analytic _).comp
    ((analyticAt_id (𝕜 := ℝ) (z := t)).smul (analyticAt_const (v := I • (argSelfAdjoint u : M))))

private lemma flow_continuous (u : G) : Continuous (flow u) :=
  continuous_induced_rng.mpr <| continuous_iff_continuousAt.mpr fun t =>
    (flow_analytic u t).continuousAt

variable [MeasurableSpace (unitary (Matrix (Fin d) (Fin d) ℂ))]
  [BorelSpace (unitary (Matrix (Fin d) (Fin d) ℂ))]
  (μ : Measure (unitary (Matrix (Fin d) (Fin d) ℂ))) [IsHaarMeasure μ] [SFinite μ]

private lemma shift_zeros (f : M → ℂ) (hf : ∀ x, AnalyticAt ℝ f x) (v : G) :
    ∀ᵐ (g : G) ∂μ, f g = 0 → f (v * g : G) = 0 := by
  let P := fun (t : ℝ) (g : G) => f (flow v t * g : G) = 0 →
    f (v * (flow v t * g) : G) = 0
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP : MeasurableSet {x : ℝ × G | P x.1 x.2} := by
    have hu : Continuous (fun x : ℝ × G => flow v x.1 * x.2) :=
      ((flow_continuous v).comp continuous_fst).mul continuous_snd
    exact (measurableSet_eq_fun (hc.comp (continuous_subtype_val.comp hu)).measurable
      measurable_const).imp (measurableSet_eq_fun (hc.comp (continuous_subtype_val.comp
        (continuous_const.mul hu))).measurable measurable_const)
  have ht : ∀ᵐ t ∂volume, ∀ᵐ (g : G) ∂μ, P t g := by
    rw [ae_ae_comm hP]
    refine ae_of_all _ fun g => ?_
    have ha : AnalyticOnNhd ℝ (fun t => f (flow v t * g : G)) Set.univ :=
      fun t _ => (hf _).comp ((flow_analytic v t).mul (analyticAt_const (v := (g : M))))
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz | hn
    · refine ae_of_all _ fun t _ => ?_
      simpa only [flow_add_one, mul_assoc, Pi.zero_apply] using
        hz (Set.mem_univ (1 + t))
    · have hn' := hn.filter_mono
        (ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ)
      rw [Measure.restrict_univ] at hn'
      exact hn'.mono fun _ h hzero => (h hzero).elim
  obtain ⟨t,ht⟩ := ht.exists
  exact (eventually_mul_left_iff μ (flow v t)
    (p := fun g => f g = 0 → f (v * g : G) = 0)).mp ht

/-- A nontrivial real analytic test on the full unitary group passes
almost surely if passing means that its value is nonzero. -/
public theorem haar_analytic_ne_zero (f : M → ℂ) (hf : ∀ x, AnalyticAt ℝ f x)
    (v : G) (hv : f v ≠ 0) : ∀ᵐ (g : G) ∂μ, f g ≠ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP : MeasurableSet {x : G × G | f x.2 = 0 → f (x.1 * x.2 : G) = 0} :=
    (measurableSet_eq_fun (hc.comp (continuous_subtype_val.comp continuous_snd)).measurable
      measurable_const).imp (measurableSet_eq_fun (hc.comp (continuous_subtype_val.comp
        (continuous_fst.mul continuous_snd))).measurable measurable_const)
  have hh : ∀ᵐ (u : G) ∂μ, ∀ᵐ (g : G) ∂μ, f g = 0 → f (u * g : G) = 0 :=
    ae_of_all _ fun u => shift_zeros μ f hf u
  rw [ae_ae_comm hP] at hh
  filter_upwards [hh] with g hg
  intro hz
  have hall : (fun u : G => f (u * g : G)) = fun _ => (0 : ℂ) :=
    ((hc.comp (continuous_subtype_val.comp (continuous_id.mul continuous_const))).ae_eq_iff_eq
      μ continuous_const).mp (hg.mono fun _ hu => hu hz)
  apply hv
  simpa using congrFun hall (v * g⁻¹)

end QatlibQuantumMeasurement.Papers.RandUnitary09
