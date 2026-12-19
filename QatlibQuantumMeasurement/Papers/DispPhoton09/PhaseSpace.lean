module

public import QatlibQuantumMeasurement.Papers.DispPhoton09.InfiniteToeplitzAndReconstruction
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Topology

/-!
# The almost-everywhere assertion in Lemma 1

In Cartesian coordinates the Gaussian-free displacement trace of a
finite generator is real analytic. It is one at the origin, so Fubini
and isolated zeros on real lines apply to the sum itself.
-/

open MeasureTheory MeasureTheory.Measure Filter Complex
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

noncomputable section

private lemma line_ae {g : ℝ → ℂ} (ha : ∀ x, AnalyticAt ℝ g x) (h : g 0 ≠ 0) :
    ∀ᵐ x ∂volume, g x ≠ 0 := by
  have hf : AnalyticOnNhd ℝ g Set.univ := fun x _ => ha x
  rcases hf.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with he|hn
  · exact (h (he (Set.mem_univ 0))).elim
  · have ht := hn.filter_mono
      (ae_restrict_le_codiscreteWithin (μ:=volume) MeasurableSet.univ)
    rwa [Measure.restrict_univ] at ht

private lemma plane_ae (f : ℂ → ℂ) (ha : ∀ z, AnalyticAt ℝ f z) (h : f 0 ≠ 0) :
    ∀ᵐ z ∂volume, f z ≠ 0 := by
  have h1 : ∀ᵐ x : ℝ ∂volume, f (x:ℂ) ≠ 0 :=
    line_ae (g:=fun x => f (x:ℂ)) (fun _ => (ha _).comp (ofRealCLM.analyticAt _)) (by simpa)
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun z => (ha z).continuousAt
  have hp : ∀ᵐ p : ℝ × ℝ ∂volume, f (measurableEquivRealProd.symm p) ≠ 0 := by
    apply (Measure.ae_prod_iff_ae_ae (measurableSet_eq_fun
      (hc.measurable.comp measurableEquivRealProd.symm.measurable) measurable_const).compl).mpr
    filter_upwards [h1] with x hx
    have he : (fun t : ℝ => f (measurableEquivRealProd.symm (x,t))) =
        (fun t : ℝ => f (x + (t:ℂ)*I)) := by funext t;rw [Complex.measurableEquivRealProd_symm_apply];congr 1;apply Complex.ext <;> simp
    change ∀ᵐ t : ℝ ∂volume, f (measurableEquivRealProd.symm (x,t)) ≠ 0
    simp_rw [show ∀ t : ℝ, f (measurableEquivRealProd.symm (x,t)) = f (x + (t:ℂ)*I)
      from fun t => congrFun he t]
    exact line_ae (g:=fun t : ℝ => f (x + (t:ℂ)*I))
      (fun t => (ha _).comp (analyticAt_const.add ((ofRealCLM.analyticAt t).mul analyticAt_const)))
      (by simpa)
  rw [← volume_preserving_equiv_real_prod.map_eq] at hp
  simpa using ae_of_ae_map volume_preserving_equiv_real_prod.measurable.aemeasurable hp

/-- The Cartesian factor multiplying exp(−|z|²/2) in (1). -/
@[expose] public def factor (m n : ℕ) (z : ℂ) :=
  (Real.sqrt ((min m n).factorial / ((max m n).factorial:ℝ)) : ℂ) *
    z^(m-n) * (-star z)^(n-m) *
    Complex.ofReal ((assocLaguerrePoly (m-n+(n-m)) (min m n)).eval (normSq z))

/-- The trace in the proof of Lemma 1, evaluated using (1). -/
@[expose] public def characteristic {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) (z : ℂ) :=
  (Real.exp (-normSq z / 2) : ℂ) * ∑ m, ∑ n, K m n * factor n.val m.val z

private lemma factor_zero (m n : ℕ) : factor m n 0 = if m=n then 1 else 0 := by
  rcases lt_trichotomy m n with hl|rfl|hg
  · simp [factor,hl.ne,Nat.sub_ne_zero_of_lt hl]
  · simp [factor,assocLaguerrePoly_eval_zero,Nat.factorial_ne_zero]
  · simp [factor,hg.ne',Nat.sub_ne_zero_of_lt hg]

private lemma factor_analytic (m n : ℕ) (x : ℂ) : AnalyticAt ℝ (factor m n) x := by
  have hr := reCLM.analyticAt x
  have hi := imCLM.analyticAt x
  have hs : AnalyticAt ℝ normSq x := by
    change AnalyticAt ℝ (fun z : ℂ => reCLM z * reCLM z + imCLM z * imCLM z) x
    exact (hr.mul hr).add (hi.mul hi)
  have hc : AnalyticAt ℝ (fun z : ℂ => star z) x := conjCLE.toContinuousLinearMap.analyticAt x
  have hp : AnalyticAt ℝ (fun z => (assocLaguerrePoly (m-n+(n-m)) (min m n)).eval
      (normSq z)) x := by
    simp only [assocLaguerrePoly,Polynomial.eval_finsetSum,Polynomial.eval_mul,
      Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X]
    exact Finset.analyticAt_fun_sum _ fun i _ => analyticAt_const.mul (hs.pow i)
  exact (((analyticAt_const.mul (analyticAt_id.pow _)).mul (hc.neg.pow _)).mul
    ((ofRealCLM.analyticAt _).comp hp))

/-- The finite trace is nonzero almost everywhere for every generator
of trace one. The almost-everywhere criterion [2] then applies. -/
public theorem characteristic_nonzero {N : ℕ} (K : Matrix (Fin N) (Fin N) ℂ) (ht : K.trace = 1) :
    ∀ᵐ z ∂volume, characteristic K z ≠ 0 := by
  let f := fun z : ℂ => ∑ m, ∑ n, K m n * factor n.val m.val z
  have ha (z : ℂ) : AnalyticAt ℝ f z :=
    Finset.analyticAt_fun_sum _ fun _ _ => Finset.analyticAt_fun_sum _ fun _ _ =>
      analyticAt_const.mul (factor_analytic _ _ z)
  have hf : f 0 = 1 := by
    simpa [f,factor_zero,Fin.val_inj,Matrix.trace,Matrix.diag_apply] using ht
  filter_upwards [plane_ae f ha (by rw [hf];exact one_ne_zero)] with z hz
  exact mul_ne_zero (by exact_mod_cast (Real.exp_pos _).ne') hz

/-- The zero set of the first excited diagonal entry contains the
whole unit circle, contrary to the finite-point argument on page 3. -/
public theorem circle_zeros (z : ℂ) (hz : normSq z = 1) : factor 1 1 z = 0 := by
  norm_num [factor,hz,assocLaguerrePoly,Finset.sum_range_succ]

/-- Pointwise approximation on events on page 3. T is the trace-class
normed space. The dual event effect is a bounded trace functional.
Trace-norm convergence is the input cited in the paper. -/
public theorem event_limit {T : Type*} [NormedAddCommGroup T] [NormedSpace ℂ T]
    (K : T) (P : ℕ → T) (ht : Tendsto P atTop (𝓝 K))
    (E : T →L[ℂ] ℂ) (he : ‖E‖ ≤ 1) (p : ℕ → ℂ) (q : ℂ)
    (hp : ∀ n, p n = E (P n)) (hq : q = E K) :
    (∀ n, ‖p n - q‖ ≤ ‖P n - K‖) ∧ Tendsto p atTop (𝓝 q) := by
  subst q
  rw [funext hp]
  refine ⟨fun n => ?_,E.continuous.continuousAt.tendsto.comp ht⟩
  rw [← map_sub]
  exact (E.le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) he)

end
end QatlibQuantumMeasurement.Papers.DispPhoton09
