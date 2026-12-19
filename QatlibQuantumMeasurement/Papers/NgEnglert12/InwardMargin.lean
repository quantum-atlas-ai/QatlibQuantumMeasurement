module

public import QatlibQuantumMeasurement.Papers.NgEnglert12.MinimaxEstimators
import Mathlib.Tactic.LinearCombination

/-!
# Full rank at a minimizer of (39)

The conclusion of arXiv:1202.5136v1 concerns the estimator selected by
the minimax problem. Positive definiteness for a supplied positive
margin does not exclude an optimum at zero. For fixed N the data space
is finite, so decreasing the allowed Bloch radius from 1 to 1−t, for
small t>0, leaves every interior report unchanged and moves all boundary
reports towards the center by the same fraction.
-/

open Finset Filter
open scoped Topology

namespace QatlibQuantumMeasurement.Papers.NgEnglert12

variable {N : ℕ}

/-- Inward parameter corresponding to radius 1−t in (38). -/
@[expose] public noncomputable def margin (t : ℝ) := (1 - (1-t)^2)/4

/-- Excess over the uniform squared probability in (36). -/
@[expose] public noncomputable def excess (D : ClickSeq N 4) : ℝ :=
  (bN N)^2 * ((∑ k, (relFreq D k)^2) - 1/4)

private lemma margin_cap (t : ℝ) : (1 - 4*margin t)/12 = (1-t)^2/12 := by
  unfold margin
  ring

private lemma boundary_factor {v : ℝ} (hv : 1/12 ≤ v) (t : ℝ) (ht : t ∈ Set.Ico 0 1) :
    1 - (if v ≤ (1 - 4*margin t)/12 then 0 else 1 - Real.sqrt (((1 - 4*margin t)/12)/v)) =
      (1-t)*Real.sqrt ((1/12)/v) := by
  have hv' : 0 < v := by linarith
  have h1 : 0 < 1-t := sub_pos.mpr ht.2
  rw [margin_cap]
  have hcap : (1-t)^2/12 ≤ v := by nlinarith [ht.1,ht.2]
  have h : Real.sqrt (((1-t)^2/12)/v) = (1-t)*Real.sqrt ((1/12)/v) := by
    rw [show ((1-t)^2/12)/v = (1-t)^2*((1/12)/v) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq h1.le]
  split
  · next he => rw [← h, le_antisymm hcap he, div_self hv'.ne', Real.sqrt_one, sub_zero]
  rw [sub_sub_cancel, h]

private lemma factor_rate (D : ClickSeq N 4) (hv : 1/12 ≤ excess D)
    (t : ℝ) (ht : t ∈ Set.Ico 0 1) :
    1 - qubitAdmixRate N (margin t) D = (1-t)*Real.sqrt ((1/12)/excess D) :=
  boundary_factor hv t ht

private lemma clipped_affine (D : ClickSeq N 4) (hv : 1/12 ≤ excess D)
    (t : ℝ) (ht : t ∈ Set.Ico 0 1) (i : Fin 4) :
    qubitAdmixProbs N (margin t) D i = (1-t)*qubitAdmixProbs N 0 D i + t/4 := by
  have he := factor_rate D hv 0 (by constructor <;> norm_num)
  rw [show margin 0 = 0 by norm_num [margin], sub_zero, one_mul] at he
  have ht' := factor_rate D hv t ht
  rw [← he] at ht'
  unfold qubitAdmixProbs admixProbs
  push_cast
  rw [show qubitAdmixRate N (margin t) D = 1 - (1-t)*(1-qubitAdmixRate N 0 D) by linarith]
  ring

private lemma interior_constant (D : ClickSeq N 4) (hv : excess D < 1/12) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, qubitAdmixProbs N (margin t) D = qubitAdmixProbs N 0 D := by
  have hh : Continuous (fun t : ℝ => (1-4*margin t)/12) := by unfold margin; fun_prop
  have he : excess D < (1-4*margin 0)/12 := by simpa [margin] using hv
  have he' : excess D < (1-4*(0:ℝ))/12 := by simpa using hv
  filter_upwards [(hh.continuousWithinAt (s := Set.Ioi (0:ℝ)) (x := 0)).eventually
    (lt_mem_nhds he)] with t ht
  unfold qubitAdmixProbs
  congr 1
  exact (ite_eq_left (show excess D ≤ (1-4*margin t)/12 from le_of_lt ht)).trans
    (ite_eq_left he'.le).symm

/-- One perturbation works for every possible observation string. -/
public theorem simultaneous_inward (N : ℕ) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ D : ClickSeq N 4,
      qubitAdmixProbs N (margin t) D = if 1/12 ≤ excess D
        then fun i => (1-t)*qubitAdmixProbs N 0 D i + t/4
        else qubitAdmixProbs N 0 D := by
  rw [Filter.eventually_all]
  intro D
  by_cases hv : 1/12 ≤ excess D
  · filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (by norm_num : (0:ℝ) < 1))] with t ht ht'
    rw [ite_eq_left hv]
    exact funext (clipped_affine D hv t ⟨le_of_lt ht,ht'⟩)
  simp only [ite_eq_right hv]
  exact interior_constant D (lt_of_not_ge hv)

/-- At the zero margin every clipped probability vector is exactly on
the physicality boundary, including a raw report on that boundary. -/
public theorem clipped_boundary (hN : 0 < N) (D : ClickSeq N 4)
    (hv : 1/12 ≤ excess D) : ∑ i, qubitAdmixProbs N 0 D i ^ 2 = 1/3 := by
  have hh : ∑ i, quantumUnprojProbs N 2 D i ^ 2 = 1/4 + excess D := by
    simpa [quantumUnprojProbs, excess] using (minimaxDieEst_purity_eq25 hN (by decide : 2 ≤ 4) D).1
  rcases hv.eq_or_lt with he | he
  · have hr : qubitAdmixRate N 0 D = 0 :=
      ite_eq_left (show excess D ≤ (1-4*(0:ℝ))/12 by linarith)
    have hr' : qubitAdmixProbs N 0 D = quantumUnprojProbs N 2 D := by
      funext i
      simp [qubitAdmixProbs, hr, admixProbs]
    rw [hr',hh,← he]; norm_num
  have hc := (qubitAdmixState_physical_and_fullRank_eq38 hN le_rfl
    (by norm_num : (0:ℝ) ≤ 1/4) D).2.2.1
  simpa using (hc (by linarith)).2

/-- With all clicks at i, the zero-margin report assigns i probability
1/2. This holds even for a single click. -/
public theorem repeated_click_boundary (hN : 0 < N) (i : Fin 4) :
    let D := fun _ : Fin N => i
    1/12 ≤ excess D ∧ qubitAdmixProbs N 0 D i = 1/2 := by
  intro D
  obtain ⟨_,hb,hab,_,hp,_⟩ := aN_bN_properties hN
  have hb' : 1/2 ≤ bN N := by
    rw [hb, le_div_iff₀ (by positivity)]
    have hs : 1 ≤ Real.sqrt (N:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hN)
    linarith
  have hf (k : Fin 4) : relFreq D k = if k = i then 1 else 0 := by
    by_cases he : k = i
    · subst k
      simp [relFreq,clickCount,D,hN.ne']
    simp [relFreq,clickCount,D,he,Ne.symm he]
  have he : excess D = (bN N)^2 * (3/4) := by
    unfold excess
    simp_rw [hf]
    norm_num [ite_pow]
  have hv : 1/12 ≤ excess D := by rw [he]; nlinarith
  refine ⟨hv,?_⟩
  have hr := factor_rate D hv 0 (by constructor <;> norm_num)
  rw [show margin 0 = 0 by norm_num [margin], sub_zero, one_mul, he] at hr
  have hx : Real.sqrt ((1/12)/((bN N)^2*(3/4))) = 1/(3*bN N) := by
    rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
    field_simp
    ring
  rw [hx] at hr
  unfold qubitAdmixProbs admixProbs quantumUnprojProbs minimaxDieEst
  rw [hf, ite_eq_left rfl, show aN N = 1-bN N by linarith,
    show qubitAdmixRate N 0 D = 1-1/(3*bN N) by linarith]
  push_cast
  field_simp
  ring

end QatlibQuantumMeasurement.Papers.NgEnglert12
