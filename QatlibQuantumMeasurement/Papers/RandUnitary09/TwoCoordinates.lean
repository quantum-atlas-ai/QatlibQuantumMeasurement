module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.PureRecord
import Mathlib.Tactic.FinCases

/-!
# Two occupied levels do not guarantee reconstruction

The implication on p. 5 preceding the diagonal formula is too strong.
An observable can have equal diagonal entries on the two occupied levels
and still generate a saturated orbit.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

private def probe : Matrix (Fin 3) (Fin 3) ℂ := !![1,1,1; 1,1,1; 1,1,-2]

private noncomputable def a : Fin 3 → ℂ := ![3/5,4/5,0]
private noncomputable def b : Fin 3 → ℂ := ![4/5,3/5,0]

private lemma difference :
    rayMatrix a - rayMatrix b = diagonal ![(-7/25 : ℂ),7/25,0] := by
  ext i j
  simp only [Matrix.sub_apply, rayMatrix, vecMulVec_apply, Pi.star_apply]
  fin_cases i <;> fin_cases j <;>
    norm_num [a, b, Matrix.diagonal_apply]

/-- The distinct trace-one pure inputs (3,4,0)/5 and (4,3,0)/5 have an
identical nonzero coherence. The special unitary generates seven
independent observables but the states agree at every time. -/
public theorem erratum_e002_two_coordinates :
    ∃ (u : specialUnitaryGroup (Fin 3) ℂ) (O : Matrix (Fin 3) (Fin 3) ℂ)
      (x y : Fin 3 → ℂ),
      O.IsHermitian ∧ O.trace = 0 ∧
      LinearIndependent ℂ (fun t : Fin 7 => orbit u O t.val) ∧
      (rayMatrix x).trace = 1 ∧ (rayMatrix y).trace = 1 ∧
      rayMatrix x 0 1 ≠ 0 ∧ rayMatrix x ≠ rayMatrix y ∧
      ∀ n, (orbit u O n * rayMatrix x).trace = (orbit u O n * rayMatrix y).trace := by
  obtain ⟨φ,h1,h2⟩ := exists_separated_phases 3
  let w : unitary (Matrix (Fin 3) (Fin 3) ℂ) :=
    ⟨diagU φ,(diagU_unitary φ).2,(diagU_unitary φ).1⟩
  obtain ⟨z,hz,hs⟩ := phase_normalize w
  have hO : ∀ i j : Fin 3, i ≠ j → probe i j ≠ 0 := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num [probe]
  have hi := (orbit_eq11_saturation φ probe ⟨0,by norm_num [probe]⟩ hO h1 h2).1
  refine ⟨⟨_,hs⟩,probe,a,b,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · show probeᴴ = probe
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [probe]
  · norm_num [probe, Matrix.trace, Fin.sum_univ_succ]
  · change LinearIndependent ℂ (fun t : Fin 7 => orbit (z • diagU φ) probe t.val)
    simp_rw [phase_orbit _ _ _ _ hz]
    exact hi
  · simp only [Matrix.trace, diag_apply, rayMatrix, vecMulVec_apply, Pi.star_apply]
    norm_num [a, Fin.sum_univ_succ, map_ofNat]
  · simp only [Matrix.trace, diag_apply, rayMatrix, vecMulVec_apply, Pi.star_apply]
    norm_num [b, Fin.sum_univ_succ, map_ofNat]
  · norm_num [rayMatrix, vecMulVec_apply, a]
  · intro he
    have h := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ => X 0 0) he
    norm_num [rayMatrix, vecMulVec_apply, a, b] at h
  · intro n
    rw [← sub_eq_zero, ← trace_sub, ← Matrix.mul_sub, difference]
    change (orbit (z • diagU φ) probe n * _).trace = _
    rw [phase_orbit _ _ _ _ hz, trace_orbit_mul_eq _ _ _ (diagU_comm_diagonal φ _) n]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
    norm_num [probe, Fin.sum_univ_succ]

end QatlibQuantumMeasurement.Papers.RandUnitary09
