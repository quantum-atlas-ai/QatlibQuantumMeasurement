module

public import QatlibQuantumMeasurement.Papers.NanoEmitter12.LocalizedResponse

/-!
# The two pathways in Eq. (5) of arXiv:1201.1765v1

The two selected double-quantum-coherence pathways are the input,
as in the paper's use of [5,29]. Only the first pulse is site resolved.
The factorization here allows nonzero fields on the other sites. The
subsequent isolated-line inversion makes additional idealizations.
-/

namespace QatlibQuantumMeasurement.Papers.NanoEmitter12

variable {Site Mode Double : Type*} [Fintype Site] [Fintype Mode] [Fintype Double]

omit [Fintype Mode] in
/-- Endnote [33]. Excitation from the ground state with a field
depending on the site, expressed in the exciton bra. -/
public theorem first_transition (c : Mode → Site → ℂ) (μ E : Site → ℂ) (e : Mode) :
    star (∑ j, c e j * (μ j * star (E j))) =
      ∑ j, star (c e j) * star (μ j) * E j := by
  rw [Complex.star_def,map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  simp only [map_mul,starRingEnd_self_apply]
  ring

/-- Each path keeps its own propagator and its third/fourth pulse
assignment. The sign in Eq. (5) is applied when combining the paths. -/
@[expose] public noncomputable def pathSum (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (field : Site → Mode → Site → ℂ) (data : PathwayData Mode Double)
    (toDouble : Mode → Double → ℂ) (toGround : Mode → ℂ)
    (freq : Double → Mode → ℂ) (ħ Ω₁ Ω₂ delay : ℂ) (i : Site) : ℂ :=
  ∑ e, ∑ e', ∑ f, ∑ j,
    toDouble e' f * toGround e' * data.secondPulse e f *
    star (c e j) * star (μ j) * field i e j * Complex.exp (-Complex.I * freq f e' * delay) /
    (ħ^3 * (Ω₂ - data.doubleFrequency f) * (Ω₁ - data.singleFrequency e))

/-- The two signed pathways give the localized kernel used by both
reconstruction and filtering, still with the complete sum over sites. -/
public theorem paths_eq5 (c : Mode → Site → ℂ) (μ : Site → ℂ)
    (field : Site → Mode → Site → ℂ) (data : PathwayData Mode Double)
    (ħ Ω₁ Ω₂ delay : ℂ) (i : Site) :
    pathSum c μ field data data.toDoubleFourth data.toGroundThird
      data.doubleToSingleFrequency ħ Ω₁ Ω₂ delay i -
    pathSum c μ field data data.toDoubleThird data.toGroundFourth
      (fun _ => data.singleFrequency) ħ Ω₁ Ω₂ delay i =
      localizedSignal c μ field (pathwayKernel data ħ Ω₁ Ω₂ delay) i := by
  simp only [pathSum,localizedSignal,← Finset.sum_sub_distrib,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun e' _ => Finset.sum_congr rfl fun f _ => ?_
  unfold pathwayKernel
  ring

end QatlibQuantumMeasurement.Papers.NanoEmitter12
