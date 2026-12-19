module

public import QatlibQuantumMeasurement.Papers.BuresRank16.MainResults.RankChange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination

/-!
# A flat direction in Theorem 3

For the smooth commuting family diag(x²+y⁴,1−x²−y⁴) near the origin,
the zero mode opens at fourth order in y. Its y-Hessian vanishes,
so the sum in (17) omits it. We evaluate the actual Bures metric
from root fidelity, independently of the directional formula.
-/

open Filter Matrix
open Qatlib.Foundations.PureStateMath Qatlib.Concepts.MixedFidelity.FidelityMetric
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.BuresRank16
noncomputable section

private def weights (q : ℝ) : Fin 2 → ℝ := ![q,1-q]

private lemma physical {q : ℝ} (hp : 0 ≤ q) (hq : q ≤ 1) : IsProbVector (weights q) := by
  constructor
  · intro i
    fin_cases i
    · exact hp
    · exact sub_nonneg.mpr hq
  · rw [Fin.sum_univ_two]
    simp [weights]

/-- State with the first population x²+y⁴. -/
@[expose] public def flatState (x y : ℝ) : Operator 2 := diagDensity ![x^2+y^4,1-(x^2+y^4)]

private lemma root_value {q t : ℝ} (hq : 0 ≤ q) (ht : t^2+q < 1) :
    Froot (diagDensity (weights q)) (diagDensity (weights (t^2+q))) =
      Real.sqrt q * Real.sqrt (t^2+q) +
      Real.sqrt (1-q) * Real.sqrt (1-(t^2+q)) := by
  have ha := physical hq (by nlinarith [sq_nonneg t])
  have hb := physical (show 0 ≤ t^2+q by positivity) ht.le
  have he := (g1 2 (diagDensity (weights q)) (diagDensity (weights (t^2+q)))
    (FinitePreparation.diagonal_density ha) (FinitePreparation.diagonal_density hb)).2.2.2.2.2.1
    _ _ ha hb
  rw [he,Fin.sum_univ_two]
  simp [weights,Real.sqrt_mul hq,Real.sqrt_mul (show 0 ≤ 1-q by nlinarith [sq_nonneg t])]

private lemma quotient (q : ℝ) (hq : 0 ≤ q) (hu : q < 1) :
    Tendsto (fun t : ℝ => 8 * (1 - Froot (diagDensity (weights q))
      (diagDensity (weights (t^2+q)))) / t^2) (𝓝[≠] 0) (𝓝 (if q=0 then 4 else 0)) := by
  let a := Real.sqrt q
  let b := Real.sqrt (1-q)
  let c := fun t : ℝ => Real.sqrt (t^2+q)
  let d := fun t : ℝ => Real.sqrt (1-(t^2+q))
  have hb : 0 < b := Real.sqrt_pos.mpr (by linarith)
  have hb' : Tendsto (fun t => b/(b+d t)) (𝓝[≠] 0) (𝓝 (1/2)) := by
    have ht : Tendsto d (𝓝[≠] 0) (𝓝 b) := by
      simpa [b,d] using ((show Continuous d by unfold d; fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    have he := (tendsto_const_nhds (x:=b)).div (ht.const_add b) (by positivity)
    rw [show b/(b+b) = 1/2 by rw [← two_mul];field_simp] at he
    exact he
  have ha' : Tendsto (fun t => a/(a+c t)) (𝓝[≠] 0) (𝓝 (if q=0 then 0 else 1/2)) := by
    by_cases hz : q = 0
    · simp [a,hz]
    have ha : 0 < a := Real.sqrt_pos.mpr (hq.lt_of_ne (Ne.symm hz))
    have ht : Tendsto c (𝓝[≠] 0) (𝓝 a) := by
      simpa [a,c] using ((show Continuous c by unfold c; fun_prop).tendsto 0).mono_left
        (nhdsWithin_le_nhds (s:={0}ᶜ))
    have he := (tendsto_const_nhds (x:=a)).div (ht.const_add a) (by positivity)
    rw [show a/(a+a) = 1/2 by rw [← two_mul];field_simp] at he
    rw [ite_eq_right hz]
    exact he
  have he := (hb'.sub ha').const_mul 8
  have he' : (8:ℝ)*(1/2 - (if q=0 then 0 else 1/2)) = (if q=0 then 4 else 0) := by
    split <;> norm_num
  rw [he'] at he
  apply he.congr'
  have ht : ∀ᶠ t : ℝ in 𝓝 0, t^2+q < 1 :=
    (show Continuous (fun t : ℝ => t^2+q) by fun_prop).continuousAt.eventually_lt
      continuousAt_const (by simpa using hu)
  filter_upwards [ht.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t h hne
  have hn : t ≠ 0 := hne
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have hc : 0 < c t := Real.sqrt_pos.mpr (by positivity)
  have hd : 0 < d t := Real.sqrt_pos.mpr (by linarith)
  have h1 : b/(b+d t)*t^2 = 1-q-b*d t := by
    have hsq : t^2 = (b-d t)*(b+d t) := by
      rw [mul_comm,← sq_sub_sq,show b^2 = 1-q from Real.sq_sqrt (by linarith),
        show d t ^2 = 1-(t^2+q) from Real.sq_sqrt (by linarith)]
      ring
    have hbb : b^2 = 1-q := Real.sq_sqrt (by linarith)
    rw [hsq,← hbb]
    field_simp
  have h2 : a/(a+c t)*t^2 = a*c t-q := by
    have hsq : t^2 = (c t-a)*(a+c t) := by
      rw [add_comm a,mul_comm,← sq_sub_sq,show a^2 = q from Real.sq_sqrt hq,
        show c t ^2 = t^2+q from Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    have haa : a^2 = q := Real.sq_sqrt hq
    field_simp
    nlinarith
  rw [root_value hq h,eq_div_iff (by positivity : t^2 ≠ 0),mul_assoc,sub_mul,h1,h2]
  change _ = 8*(1-(a*c t+b*d t))
  ring


/-- Four times the metric in the x coordinate at (0,y). -/
@[expose] public def flatMetric (y : ℝ) := if y=0 then (4:ℝ) else 0

/-- A smooth two-level example for the zero directional Hessian case
omitted by Eq. (17). The metric in this statement is computed from
native root fidelity on a neighborhood of (0,0). -/
public theorem flat_jump :
    (∀ x y : ℝ, x^2+y^4 < 1 → IsDensityOperator (flatState x y)) ∧
    deriv (deriv (fun x : ℝ => x^2)) 0 = 2 ∧
    deriv (deriv (fun y : ℝ => y^4)) 0 = 0 ∧
    (∀ y : ℝ, y^4 < 1 → Tendsto (fun t : ℝ =>
      8 * (1-Froot (flatState 0 y) (flatState t y))/t^2) (𝓝[≠] 0) (𝓝 (flatMetric y))) ∧
    (∀ᶠ y : ℝ in 𝓝[≠] 0, flatMetric y - flatMetric 0 = -4) ∧
    ¬ ContinuousAt flatMetric 0 := by
  have he : ∀ᶠ y : ℝ in 𝓝[≠] 0, flatMetric y = 0 := by
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp [flatMetric,show y ≠ 0 from hy]
  refine ⟨?_,?_,?_,?_,he.mono (fun y h => by rw [h];norm_num [flatMetric]),?_⟩
  · intro x y ht
    exact FinitePreparation.diagonal_density (physical (by positivity) ht.le)
  · have hd : deriv (fun x : ℝ => x^2) = fun x => 2*x := by
      ext x
      simp
    rw [hd]
    simp
  · have hd : deriv (fun y : ℝ => y^4) = fun y => 4*y^3 := by
      ext y
      simp
    rw [hd]
    simp
  · intro y hy
    have hf := quotient (y^4) (by positivity) hy
    simpa [flatState,weights,flatMetric] using hf
  · intro hc
    have h0 : Tendsto flatMetric (𝓝[≠] 0) (𝓝 0) :=
      tendsto_const_nhds.congr' (he.mono (fun y hy => hy.symm))
    have hz := tendsto_nhds_unique (hc.tendsto.mono_left nhdsWithin_le_nhds) h0
    norm_num [flatMetric] at hz

end
end QatlibQuantumMeasurement.Papers.BuresRank16
