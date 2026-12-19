module

public import QatlibQuantumMeasurement.Papers.NgEnglert12.InwardMargin
import Mathlib.Tactic.LinearCombination

/-!
# Zero margin is suboptimal for the tetrahedral minimax problem

For every physical input at least one repeated-click record with positive
probability has a distinct boundary report. The part of the squared error
on such records is therefore strictly positive, uniformly over the compact
Bloch ball. Shrinking the radius by t removes at least t times this error
up to a quadratic remainder.
-/

open Finset Filter
open scoped Topology ComplexOrder

namespace QatlibQuantumMeasurement.Papers.NgEnglert12

variable {N : ℕ}
local notation "P" => Fin 4 → ℝ
local notation "S" => Fin 3 → ℝ

private lemma inward_loss (x p : P) (hx : ∑ i, x i = 1) (hp : ∑ i, p i = 1)
    (hx2 : ∑ i, x i ^ 2 = 1/3) (hp2 : ∑ i, p i ^ 2 ≤ 1/3) (t : ℝ) (ht : 0 ≤ t) :
    vecSqErr (fun i => (1-t)*x i + t/4) p ≤
      vecSqErr x p - t*vecSqErr x p + t^2/12 := by
  have he (i : Fin 4) :
      ((1-t)*x i + t/4 - p i)^2 =
      (1-t)*(x i - p i)^2 + t*(p i)^2 + (t^2-t)*(x i)^2 +
        (t-t^2)/2 * x i - t/2 * p i + t^2/16 := by ring
  unfold vecSqErr
  simp_rw [he]
  rw [sum_add_distrib, sum_sub_distrib, sum_add_distrib, sum_add_distrib, sum_add_distrib]
  simp only [← mul_sum,hx,hp,hx2,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linear_combination t * hp2

private noncomputable def contribution (D : ClickSeq N 4) (p : P) : ℝ :=
  if 1/12 ≤ excess D then vecSqErr (qubitAdmixProbs N 0 D) p else 0

private noncomputable def boundaryRisk (N : ℕ) (s : S) : ℝ :=
  ∑ D : ClickSeq N 4, multinomLik D (tetraBornProb s) * contribution D (tetraBornProb s)

private lemma risk_positive (hN : 0 < N) (s : S) (hs : blochNormSq s ≤ 1) :
    0 < boundaryRisk N s := by
  let p := tetraBornProb s
  have hp : ∑ i, p i = 1 := (tetraBornProb_properties s).1
  have hp0 : ∀ i, 0 ≤ p i := (tetraBornProb_properties s).2.2.2 hs
  have hp2 : ∑ i, p i ^ 2 ≤ 1/3 := by
    unfold p
    rw [(tetraBornProb_properties s).2.2.1]
    linarith
  obtain ⟨i,hi,hsmall⟩ : ∃ i, 0 < p i ∧ p i < 1/2 := by
    by_contra! h
    have hu : ∑ i, 1/2 * p i ≤ ∑ i, p i ^ 2 := by
      refine sum_le_sum fun i _ => ?_
      rcases (hp0 i).eq_or_lt with h0 | h0
      · rw [← h0]; norm_num
      rw [sq]
      exact mul_le_mul_of_nonneg_right (h i h0) h0.le
    rw [← mul_sum, hp] at hu
    linarith
  let X (D : ClickSeq N 4) := multinomLik D p * contribution D p
  have hpos (D : ClickSeq N 4) : 0 ≤ X D := by
    refine mul_nonneg (prod_nonneg fun _ _ => hp0 _) ?_
    unfold contribution
    split
    · exact sum_nonneg fun _ _ => sq_nonneg _
    exact le_rfl
  let D := fun _ : Fin N => i
  have hx : 0 < X D := by
    refine mul_pos (prod_pos fun _ _ => hi) ?_
    obtain ⟨hv,hq⟩ := repeated_click_boundary hN i
    change 1/12 ≤ excess D at hv
    change qubitAdmixProbs N 0 D i = 1/2 at hq
    rw [contribution, ite_eq_left hv]
    exact sum_pos' (fun _ _ => sq_nonneg _) ⟨i,mem_univ i,
      sq_pos_of_pos (sub_pos.mpr (hsmall.trans_eq hq.symm))⟩
  exact hx.trans_le (single_le_sum (f := X) (fun a _ => hpos a) (mem_univ D))

private lemma risk_bound (hN : 0 < N) (s : S) (hs : blochNormSq s ≤ 1)
    (t : ℝ) (ht : 0 ≤ t) (hpert : ∀ D : ClickSeq N 4,
      qubitAdmixProbs N (margin t) D = if 1/12 ≤ excess D
        then fun i => (1-t)*qubitAdmixProbs N 0 D i + t/4
        else qubitAdmixProbs N 0 D) :
    vecRisk multinomLik (qubitAdmixProbs N (margin t)) (tetraBornProb s) ≤
      vecRisk multinomLik (qubitAdmixProbs N 0) (tetraBornProb s) -
        t*boundaryRisk N s + t^2/12 := by
  let p := tetraBornProb s
  have hp := (tetraBornProb_properties s).1
  have hp0 := (tetraBornProb_properties s).2.2.2 hs
  have hp2 : ∑ i, (tetraBornProb s i)^2 ≤ 1/3 := by
    rw [(tetraBornProb_properties s).2.2.1]; linarith
  have hD (D : ClickSeq N 4) :
      vecSqErr (qubitAdmixProbs N (margin t) D) p ≤
      vecSqErr (qubitAdmixProbs N 0 D) p - t*contribution D p + t^2/12 := by
    rw [hpert,contribution]
    split_ifs with hv
    · exact inward_loss _ p
        (qubitAdmixState_physical_and_fullRank_eq38 hN le_rfl
          (by norm_num : (0:ℝ) ≤ 1/4) D).1 hp (clipped_boundary hN D hv) hp2 t ht
    rw [mul_zero,sub_zero]
    exact le_add_of_nonneg_right (by positivity)
  have h := sum_le_sum (s := univ) fun (D : ClickSeq N 4) _ => mul_le_mul_of_nonneg_left (hD D)
    (show 0 ≤ multinomLik D p from prod_nonneg fun _ _ => hp0 _)
  simp only [mul_add, mul_sub, mul_left_comm (multinomLik _ _) t, sum_add_distrib,
    sum_sub_distrib, ← mul_sum, ← sum_mul, sum_multinomLik_eq_one hp, one_mul, p] at h
  exact h

private def inputs := {s : S | blochNormSq s ≤ 1}

private theorem compact_inputs : IsCompact inputs := by
  have hc : IsClosed inputs := isClosed_le (by unfold blochNormSq; fun_prop) continuous_const
  refine (isCompact_closedBall (0 : S) 1).of_isClosed_subset hc ?_
  intro s hs
  rw [Metric.mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
  intro i
  have h : (s 0)^2 + (s 1)^2 + (s 2)^2 ≤ 1 := hs
  rw [Real.norm_eq_abs,abs_le]
  have hu : (s i)^2 ≤ 1 := by
    match i with
    | 0 => nlinarith [sq_nonneg (s 1), sq_nonneg (s 2)]
    | 1 => nlinarith [sq_nonneg (s 0), sq_nonneg (s 2)]
    | 2 => nlinarith [sq_nonneg (s 0), sq_nonneg (s 1)]
  constructor <;> nlinarith

private lemma continuous_part (N : ℕ) : Continuous (boundaryRisk N) := by
  refine continuous_finsetSum _ fun D _ => ?_
  unfold contribution
  split <;> unfold multinomLik tetraBornProb
  · unfold vecSqErr
    fun_prop
  fun_prop

private lemma continuous_loss (N : ℕ) (e : ℝ) :
    Continuous (fun s : S => 6 * vecRisk multinomLik (qubitAdmixProbs N e) (tetraBornProb s)) := by
  unfold vecRisk multinomLik vecSqErr tetraBornProb
  fun_prop

/-- Maximum Hilbert–Schmidt risk in (39), using the exact tetrahedral
probability representation. -/
@[expose] public noncomputable def worstRisk (N : ℕ) (e : ℝ) : ℝ :=
  sSup ((fun s : S => 6 * vecRisk multinomLik (qubitAdmixProbs N e) (tetraBornProb s)) ''
    {s : S | blochNormSq s ≤ 1})

/-- There is a feasible inward margin with strictly smaller worst-case
risk than the zero-margin correction in (36). -/
public theorem zero_margin_suboptimal (hN : 0 < N) :
    ∃ e ∈ Set.Ioc (0:ℝ) (1/4), worstRisk N e < worstRisk N 0 := by
  have hne : inputs.Nonempty := ⟨0,by simp [inputs, blochNormSq]⟩
  obtain ⟨s₀,h₀,hmin⟩ := compact_inputs.exists_isMinOn hne (continuous_part N).continuousOn
  have hg := risk_positive hN s₀ h₀
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t ∧ t < 1 ∧ t < boundaryRisk N s₀ := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds
      (by norm_num : (0:ℝ) < 1)), mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hg)]
      with t ht h1 h2
    exact ⟨ht,h1,h2⟩
  obtain ⟨t,hpert,ht,ht1,htu⟩ := ((simultaneous_inward N).and hev).exists
  refine ⟨margin t,⟨by unfold margin; nlinarith,by unfold margin; nlinarith [sq_nonneg (1-t)]⟩,?_⟩
  obtain ⟨s,hs,hmax⟩ := compact_inputs.exists_isMaxOn hne (continuous_loss N (margin t)).continuousOn
  have he := risk_bound hN s hs t ht.le hpert
  have hsm : boundaryRisk N s₀ ≤ boundaryRisk N s := hmin hs
  have hlt : t^2 < t*boundaryRisk N s := by
    rw [sq]; exact mul_lt_mul_of_pos_left (htu.trans_le hsm) ht
  have h0 := (compact_inputs.image (continuous_loss N 0)).bddAbove
  change sSup (_ '' inputs) < sSup (_ '' inputs)
  refine lt_of_le_of_lt (csSup_le (hne.image _) (Set.forall_mem_image.mpr fun _ hx => hmax hx)) ?_
  exact lt_of_lt_of_le (by dsimp; nlinarith [sq_nonneg t])
    (le_csSup h0 (Set.mem_image_of_mem _ hs))

/-- The full-rank assertion of §4(i) for the actual estimator in (39).
A minimizer exists, and every minimizing parameter gives strictly
positive density matrices on all records, at every finite N ≥ 1. -/
public theorem restricted_minimax_full_rank_eq39 (hN : 0 < N) :
    let optimal := fun e => e ∈ Set.Icc (0:ℝ) (1/4) ∧
      ∀ e' ∈ Set.Icc (0:ℝ) (1/4), worstRisk N e ≤ worstRisk N e'
    (∃ e, optimal e) ∧ ∀ e, optimal e → 0 < e ∧ ∀ D : ClickSeq N 4,
      IsDensityMatrix (qubitAdmixState N e D) ∧ (qubitAdmixState N e D).PosDef := by
  intro optimal
  refine ⟨(qubitAdmix_restricted_minimax_exists_eq39 hN).2,?_⟩
  rintro e ⟨he,ho⟩
  have hp : 0 < e := by
    rcases he.1.eq_or_lt with he' | he'
    · obtain ⟨v,hv,hv'⟩ := zero_margin_suboptimal hN
      exact False.elim (hv'.not_ge (he'.symm ▸ ho v ⟨hv.1.le,hv.2⟩))
    exact he'
  refine ⟨hp,fun D => ?_⟩
  have h := (qubitAdmixState_physical_and_fullRank_eq38 hN he.1 he.2 D).2.2.2
  exact ⟨h.1,(h.2 hp).1⟩

end QatlibQuantumMeasurement.Papers.NgEnglert12
