module

public import QatlibQuantumMeasurement.Papers.BlumeKohout10.HedgedLikelihoodBounds
public import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The dense add-β points of Appendix B

The counts below are integers. First-order optimality is tested on
directions of sum zero, so no derivative normal to the simplex is
prescribed. The function g is the difference between two log hedges.
-/

open Filter Topology

namespace QatlibQuantumMeasurement.Papers.BlumeKohout10

variable {d : ℕ}

@[expose] public def Interior (x : Fin d → ℝ) : Prop :=
  (∀ i, 0 < x i) ∧ ∑ i, x i = 1

/-- The empirical count vectors in Appendix B are dense after adding
the pseudocount and normalizing. -/
public theorem addBeta_dense {x : Fin d → ℝ} (hx : Interior x) (β : ℝ) :
    Tendsto (fun t : ℝ => addBetaEst (fun i => (⌊x i * t⌋₊ : ℝ)) β) atTop (𝓝 x) := by
  have h (i : Fin d) : Tendsto (fun t : ℝ => (⌊x i * t⌋₊ : ℝ) / t) atTop (𝓝 (x i)) :=
    tendsto_nat_floor_mul_div_atTop (hx.1 i).le
  have hsum := tendsto_finsetSum Finset.univ (fun i _ => h i)
  rw [hx.2] at hsum
  have den := hsum.add (tendsto_const_nhds.div_atTop
    (a := (d : ℝ)*β) tendsto_id)
  rw [add_zero] at den
  apply tendsto_pi_nhds.mpr
  intro i
  have num := (h i).add (tendsto_const_nhds.div_atTop (a := β) tendsto_id)
  rw [add_zero] at num
  have lim := num.div den one_ne_zero
  rw [div_one] at lim
  apply lim.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  dsimp [addBetaEst]
  rw [← Finset.sum_div,← add_div,← add_div,div_div_div_cancel_right₀ ht.ne']

private theorem path_derivative (x v : Fin d → ℝ) (t : ℝ) :
    HasDerivAt (fun r : ℝ => x + r • v) v t := by
  simpa using ((hasDerivAt_id' t).smul_const v).const_add x

private theorem along {g : (Fin d → ℝ) → ℝ} (x v : Fin d → ℝ) (t : ℝ)
    (hg : ContDiffAt ℝ 1 g (x+t • v)) :
    HasDerivAt (fun r : ℝ => g (x+r • v)) (fderiv ℝ g (x+t • v) v) t :=
  (hg.differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (path_derivative x v t)

private theorem score_zero (hd : 0 < d) {β : ℝ} (hb : 0 < β)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ x, Interior x → ContDiffAt ℝ 1 g x)
    (n : Fin d → ℕ)
    (hm : ∀ x, Interior x →
      g x + ∑ i, ((n i : ℝ) + β) * Real.log (x i) ≤
      g (addBetaEst (fun i => (n i : ℝ)) β) +
      ∑ i, ((n i : ℝ) + β) * Real.log (addBetaEst (fun i => (n i : ℝ)) β i))
    (v : Fin d → ℝ) (hv : ∑ i, v i = 0) :
    fderiv ℝ g (addBetaEst (fun i => (n i : ℝ)) β) v = 0 := by
  let x := addBetaEst (fun i => (n i : ℝ)) β
  have hx : Interior x := by
    have h := addBetaEst_valid hd (n := fun i => (n i : ℝ)) (fun _ => by positivity) hb
    exact ⟨h.1,h.2.1⟩
  let f (t : ℝ) := g (x+t • v) + ∑ i, ((n i : ℝ)+β) * Real.log (x i + t * v i)
  have hmax : IsLocalMax f 0 := by
    have hp : ∀ᶠ t : ℝ in 𝓝 0, ∀ i, 0 < x i + t * v i := by
      apply eventually_all.mpr
      intro i
      exact (show ContinuousAt (fun t => x i + t * v i) (0 : ℝ) by fun_prop).eventually
        (lt_mem_nhds (by simpa using hx.1 i))
    filter_upwards [hp] with t ht
    have e := hm (x + t • v) ⟨ht,by
      simp [Finset.sum_add_distrib,← Finset.mul_sum,hv,hx.2]⟩
    simpa [f,x] using e
  have hs : HasDerivAt (fun t : ℝ => ∑ i, ((n i : ℝ)+β) * Real.log (x i + t * v i))
      (∑ i, ((n i : ℝ) + β) * (v i / x i)) 0 := by
    apply HasDerivAt.fun_sum
    intro i _
    have e := ((((hasDerivAt_id' (0 : ℝ)).mul_const (v i)).const_add (x i)).log
      (by simpa using (hx.1 i).ne')).const_mul ((n i : ℝ)+β)
    simpa using e
  have he : (∑ i, ((n i : ℝ) + β) * (v i / x i)) = 0 := by
    let c := (∑ i, (n i : ℝ)) + (d : ℝ)*β
    have h (i : Fin d) : ((n i : ℝ)+β) * (v i / x i) = c * v i := by
      change ((n i : ℝ)+β) * (v i / (((n i : ℝ)+β)/c)) = _
      have ht : 0 < (n i : ℝ)+β := by positivity
      rw [div_div_eq_mul_div]
      field_simp
    simp_rw [h]
    rw [← Finset.mul_sum,hv,mul_zero]
  rw [he] at hs
  have hn := along (g := g) x v 0 (by simpa using hg x hx)
  simpa using hmax.hasDerivAt_eq_zero (hn.add hs)

/-- If adding a smooth perturbation g to the log determinant hedge
preserves all the optimum reports, g is constant on the open simplex. -/
public theorem simplex_constant (hd : 0 < d) {β : ℝ} (hb : 0 < β)
    {g : (Fin d → ℝ) → ℝ} (hg : ∀ x, Interior x → ContDiffAt ℝ 1 g x)
    (hm : ∀ (n : Fin d → ℕ) x, Interior x →
      g x + ∑ i, ((n i : ℝ) + β) * Real.log (x i) ≤
      g (addBetaEst (fun i => (n i : ℝ)) β) +
      ∑ i, ((n i : ℝ) + β) * Real.log (addBetaEst (fun i => (n i : ℝ)) β i))
    {x y : Fin d → ℝ} (hx : Interior x) (hy : Interior y) : g x = g y := by
  let v := y - x
  have hv : ∑ i, v i = 0 := by simp [v,Finset.sum_sub_distrib,hx.2,hy.2]
  have zero (p : Fin d → ℝ) (hp : Interior p) : fderiv ℝ g p v = 0 := by
    have lim := ((hg p hp).continuousAt_fderiv one_ne_zero).tendsto.comp (addBeta_dense hp β)
    have hc : Continuous (fun D : (Fin d → ℝ) →L[ℝ] ℝ => D v) := by fun_prop
    apply tendsto_nhds_unique (hc.continuousAt.tendsto.comp lim)
    exact tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun t =>
      (score_zero hd hb hg (fun i => ⌊p i * t⌋₊) (hm _) v hv).symm)
  have hline (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) : Interior (x+t • v) := by
    constructor
    · intro i
      change 0 < x i + t * (y i - x i)
      rcases ht.1.eq_or_lt with rfl|h
      · simpa using hx.1 i
      · nlinarith [mul_pos h (hy.1 i),mul_nonneg (sub_nonneg.mpr ht.2) (hx.1 i).le]
    · simp [Finset.sum_add_distrib,← Finset.mul_sum,hv,hx.2]
  have hder (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
      HasDerivAt (fun u : ℝ => g (x+u • v)) 0 t := by
    rw [← zero _ (hline t ht)]
    exact along x v t (hg _ (hline t ht))
  obtain ⟨t,_,he⟩ := exists_hasDerivAt_eq_slope (fun u : ℝ => g (x+u • v))
    (fun _ => 0) zero_lt_one (fun u hu => (hder u hu).continuousAt.continuousWithinAt)
    (fun u hu => hder u (Set.Ioo_subset_Icc_self hu))
  symm
  simpa [v,sub_eq_zero] using he.symm

end QatlibQuantumMeasurement.Papers.BlumeKohout10
