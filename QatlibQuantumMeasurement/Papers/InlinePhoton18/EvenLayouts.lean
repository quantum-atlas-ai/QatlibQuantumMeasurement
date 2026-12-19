module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts

/-!
# Quarter-revival spacing in the symmetric and shifted layouts

In the printed convention ηL=2π. The M=8 symmetric layout and, at
zero first offset, the shifted four-detector layout both select only
quarter-revival positions. The transfer row projectors at those
positions have real entries.
-/

open Complex Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

private noncomputable def circular (s : ℂ) : ModeMatrix :=
  (1/2:ℝ) • vecMulVec ![1,s] (star ![1,s])

private theorem circular_density (s : ℂ) (hs : s * (starRingEnd ℂ) s = 1) :
    (circular s).PosSemidef ∧ (circular s).trace = 1 := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  norm_num [circular, trace_fin_two, vecMulVec, Complex.real_smul, hs]

private theorem lattice (b c : ℝ) (q : Fin 2) (m : ℕ) :
    detectorCount b c (m * Real.pi / 2) q (circular I) =
      detectorCount b c (m * Real.pi / 2) q (circular (-I)) := by
  induction m using Nat.twoStepInduction with
  | zero =>
    norm_num [detectorCount, analysisProjector, transfer_zero_phase, circular, trace_fin_two,
      Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, Complex.real_smul]
    fin_cases q <;> norm_num
  | one =>
    fin_cases q <;>
      norm_num [detectorCount, analysisProjector, transfer, circular, trace_fin_two,
        Matrix.mul_apply, Fin.sum_univ_two, vecMulVec, Complex.real_smul, Real.cos_pi_div_two,
        Real.sin_pi_div_two, I_mul_I]
    all_goals ring_nf
  | more m h _ =>
    rw [show ((↑(m+2):ℝ) * Real.pi / 2) = m * Real.pi/2 + Real.pi by push_cast;ring,
      detectorCount_add_pi, detectorCount_add_pi, h]

/-- Two distinct pure states give identical readings on both guides at
every quarter-revival multiple, at any nondegenerate detuning. In
particular M=8 has spacing 2L/8 and fails the claimed M≥6 guarantee. -/
public theorem quarter_revival_ambiguity (β C : ℝ) (hη : frequency β C ≠ 0) :
    ∃ ρ σ : ModeMatrix, ρ.PosSemidef ∧ σ.PosSemidef ∧ ρ.trace = 1 ∧ σ.trace = 1 ∧
      ρ ≠ σ ∧ ∀ (m : ℕ) (q : Fin 2),
        physicalCount β C (m * revivalLength β C / 4) q ρ =
        physicalCount β C (m * revivalLength β C / 4) q σ := by
  have hp := circular_density I (by simp)
  have hm := circular_density (-I) (by simp)
  refine ⟨circular I, circular (-I), hp.1, hm.1, hp.2, hm.2, ?_, ?_⟩
  · intro h
    have := congrArg (fun M : ModeMatrix => (M 1 0).im) h
    norm_num [circular, vecMulVec, Complex.real_smul] at this
  intro m q
  have he : frequency β C * (m * revivalLength β C / 4) = m * Real.pi / 2 := by
    unfold revivalLength
    field_simp
    ring
  unfold physicalCount
  simp only [he]
  exact lattice _ _ _ _

end QatlibQuantumMeasurement.Papers.InlinePhoton18
