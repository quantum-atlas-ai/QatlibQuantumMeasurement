module

public import QatlibQuantumMeasurement.Papers.DeltaQuench19.Responses
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FinCases

/-!
# Limits of the readout in arXiv:1906.00474v1

A pair of normalized states gives identical projection probabilities
even for arbitrary quench phases. The continuous observation below
concerns an ordinary phase multiplier localized at a single point,
distinct from a finite temporal bin or a distributional operation.
-/

open Complex MeasureTheory

namespace QatlibQuantumMeasurement.Papers.DeltaQuench19

/-- The two possible locations of a single occupied coordinate cannot be
distinguished by a uniform postselection. Both reference weights are 1/2. -/
public theorem basis_ambiguity :
    ∃ (b x y : Fin 2 → ℂ), (∑ i, normSq (b i)) = 1 ∧
      (∀ i, b i = (Real.sqrt 2 : ℂ) / 2) ∧ postAmp x x = 1 ∧ postAmp y y = 1 ∧
      postAmp x y = 0 ∧ normSq (postAmp b x) = 1/2 ∧ normSq (postAmp b y) = 1/2 ∧
      ∀ i t, postWeight b x i t = postWeight b y i t := by
  let b : Fin 2 → ℂ := fun _ => (Real.sqrt 2 : ℂ) / 2
  let x : Fin 2 → ℂ := ![1,0]
  let y : Fin 2 → ℂ := ![0,1]
  have h : normSq ((Real.sqrt 2 : ℂ)/2) = 1/2 := by
    norm_num [normSq_apply,div_eq_mul_inv]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hx : postAmp b x = (Real.sqrt 2 : ℂ) / 2 := by
    simp [postAmp,dotProduct,x,b,Fin.sum_univ_two,map_ofNat]
  have hy : postAmp b y = (Real.sqrt 2 : ℂ) / 2 := by
    simp [postAmp,dotProduct,y,b,Fin.sum_univ_two,map_ofNat]
  refine ⟨b,x,y,?_,fun _ => rfl,?_,?_,?_,?_,?_,?_⟩
  · simp only [b,Fin.sum_univ_two,h]; norm_num
  · simp [postAmp,dotProduct,x,Fin.sum_univ_two]
  · simp [postAmp,dotProduct,y,Fin.sum_univ_two]
  · simp [postAmp,dotProduct,x,y,Fin.sum_univ_two]
  · rw [hx]; exact h
  · rw [hy]; exact h
  · intro i t
    have ht : normSq ((Real.sqrt 2 : ℂ)/2 + phase t * ((Real.sqrt 2 : ℂ)/2)) =
        normSq ((Real.sqrt 2 : ℂ)/2) := by
      rw [phase, sub_mul,one_mul,add_sub_cancel,normSq_mul]
      simp [normSq_eq_norm_sq]
    rw [postWeight,postWeight,amp_quench,amp_quench,hx,hy]
    fin_cases i <;> simp [component,x,y,b,map_ofNat,ht]

/-- In the atomless temporal model, multiplying by a phase only at a
single point leaves every ordinary overlap integral unchanged. -/
public theorem singleton_quench (ψ b : ℝ → ℂ) (a θ : ℝ) :
    (∫ t, star (b t) * (if t = a then exp (θ * I) * ψ t else ψ t)) =
      ∫ t, star (b t) * ψ t := by
  apply integral_congr_ae
  filter_upwards [volume.ae_ne a] with t ht
  simp [ht]

end QatlibQuantumMeasurement.Papers.DeltaQuench19
