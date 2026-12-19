module

public import QatlibQuantumMeasurement.Papers.FastSimple19.FastSimpleProjection
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# A compatible three-outcome example for Proposition II.1(2)

The first two effects split the projector onto the first basis state
in proportions 1/3 and 2/3. Both updates set the same population.
-/

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.FastSimple19

/-- The denominator printed on page 5 fails for non-projective effects
of a single POVM, even when the probabilities come from a physical state. -/
public theorem composition_counterexample :
    ∃ E F G T X : Matrix (Fin 2) (Fin 2) ℂ,
      E.PosSemidef ∧ F.PosSemidef ∧ G.PosSemidef ∧ E+F+G = 1 ∧
      IsPhysical T ∧ IsPhysical X ∧
      let p := (T * E).trace
      let q := (T * F).trace
      pio F q (pio E p X) ≠ pio E p X + pio F q X - X -
        (((p - (X*E).trace) * (E*F).trace) / F.trace ^ 2) • F := by
  let E : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1/3,0]
  let F : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![2/3,0]
  let G : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![0,1]
  let T : Matrix (Fin 2) (Fin 2) ℂ := diagonal ![1,0]
  have ht : T.PosSemidef :=
    PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  have hg : G.PosSemidef :=
    PosSemidef.diagonal (by intro i; fin_cases i <;> norm_num)
  refine ⟨E,F,G,T,G,PosSemidef.diagonal ?_,PosSemidef.diagonal ?_,hg,?_,
    ⟨ht.isHermitian,ht,?_⟩,⟨hg.isHermitian,hg,?_⟩,?_⟩
  · intro i; fin_cases i <;> norm_num [Complex.nonneg_iff]
  · intro i; fin_cases i <;> norm_num [Complex.nonneg_iff]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [E,F,G,diagonal_apply,Matrix.one_apply]
  · simp [T,trace,Fin.sum_univ_two]
  · simp [G,trace,Fin.sum_univ_two]
  · dsimp only
    intro e
    have he := congrFun (congrFun e 0) 0
    norm_num [pio,E,F,G,T,trace,Fin.sum_univ_two,mul_apply] at he

end QatlibQuantumMeasurement.Papers.FastSimple19
