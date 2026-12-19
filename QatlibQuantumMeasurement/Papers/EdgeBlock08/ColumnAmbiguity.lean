module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.FourSettings
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Eq. (5.2) specifies a column, while (5.4b) measures a row

For equatorial input directions set z = exp(−iφ/2)/√2. The determinant-one
completion of (5.2) has up row (z,−z) for every such phase. Even knowing
all four conditioned matrices then loses the sign of a Y eigenstate.
-/

open Matrix Complex
open scoped ComplexOrder ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

/-- A determinant-one completion of the equatorial column in (5.2). -/
public def equatorTurn (z : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![z, -z; conj z, conj z]

public theorem equator_completion {z : ℂ} (hz : z * conj z = 1/2) :
    (equatorTurn z)ᴴ * equatorTurn z = 1 ∧ (equatorTurn z).det = 1 ∧
    equatorTurn z 0 0 = z ∧ equatorTurn z 1 0 = conj z := by
  have h : conj z * z = 1/2 := by rwa [mul_comm]
  refine ⟨?_,?_,rfl,rfl⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [equatorTurn, Matrix.mul_apply, Fin.sum_univ_two, hz, h]
  · norm_num [equatorTurn, Matrix.det_fin_two, hz]

variable {d : Type*} [Fintype d] [DecidableEq d]

private def spinVector (k : d) (u : ℂ) (x : Fin 2 × d) : ℂ :=
  if x.2 = k then (if x.1 = 0 then 1 else u) else 0

private noncomputable def spinDensity (k : d) (u : ℂ) :=
  (1/2 : ℝ) • vecMulVec (spinVector k u) (star (spinVector k u))

private theorem physical (k : d) (u : ℂ) (hu : u * conj u = 1) :
    (spinDensity k u).PosSemidef ∧ (spinDensity k u).trace = 1 := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2), ?_⟩
  rw [spinDensity, Matrix.trace_smul, Matrix.trace_vecMulVec]
  norm_num [dotProduct, spinVector, Fintype.sum_prod_type, Fin.sum_univ_two,
    apply_ite (starRingEnd ℂ), ite_mul, hu, Complex.real_smul]

/-- The lost coherence is undetectable for every subsequent wait and rotation,
even with an unbounded number of repetitions. -/
public theorem column_ambiguity (k : d) (a b : ℂ) :
    ∃ ρ σ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ, ρ.PosSemidef ∧ σ.PosSemidef ∧
      ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      ∀ W : Matrix (Fin 2 × d) (Fin 2 × d) ℂ, ∀ n : ℕ,
      ∀ R ∈ ({1, !![0,-1; 1,0], equatorTurn a, equatorTurn b} :
        Set (Matrix (Fin 2) (Fin 2) ℂ)),
        jointTrace W (edgeAction R) ρ n = jointTrace W (edgeAction R) σ n := by
  have hp := physical k I (by simp)
  have hm := physical k (-I) (by simp)
  refine ⟨spinDensity k I, spinDensity k (-I), hp.1, hm.1, hp.2, hm.2, ?_, ?_⟩
  · intro he
    have hz := congrArg (fun M : Matrix (Fin 2 × d) (Fin 2 × d) ℂ => (M (1,k) (0,k)).im) he
    norm_num [spinDensity, vecMulVec, spinVector, Complex.real_smul] at hz
  intro W n R hR
  rw [joint_eq_reduced, joint_eq_reduced]
  congr 1
  ext i j
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hR
  rw [edge_block, edge_block]
  by_cases hi : i = k
  · subst i
    by_cases hj : j = k
    · subst j
      rcases hR with rfl | rfl | rfl | rfl <;>
        simp [spinDensity, vecMulVec, spinVector, equatorTurn, Complex.real_smul]
    · simp [spinDensity, vecMulVec, spinVector, hj]
  · simp [spinDensity, vecMulVec, spinVector, hi]

end QatlibQuantumMeasurement.Papers.EdgeBlock08
