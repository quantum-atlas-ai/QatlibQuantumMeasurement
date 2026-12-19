module

public import QatlibQuantumMeasurement.Papers.DynDecohQST20.DistinctTimes
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# The actual trace measurements in Theorems 1 and 2

The upper triangular entries of the dynamic matrices are indexed in
lexicographic order as in (10) and (24). The coefficient of each decaying
exponential is the sum from the two corresponding transposed entries of
the trace. No positivity property of the multipliers is built into these
algebraic calculations.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

@[expose] public section

noncomputable def invRoot (n : ℕ) : ℂ := (Real.sqrt n : ℂ)⁻¹

/-- Qutrit observables (12). -/
noncomputable def obs3a : Matrix (Fin 3) (Fin 3) ℂ :=
  !![1,1,-I; 1,-1,-I; I,I,0]

noncomputable def obs3b : Matrix (Fin 3) (Fin 3) ℂ :=
  !![invRoot 3,-I,1; I,invRoot 3,1; 1,1,-2 * invRoot 3]

/-- The two repeated observables (25) and the additional diagonal one (26). -/
noncomputable def obs4a : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1,-I,1; 1,-1,-I,1; I,I,0,-I; 1,1,I,0]

noncomputable def obs4b : Matrix (Fin 4) (Fin 4) ℂ :=
  !![invRoot 3,-I,1,-I; I,invRoot 3,1,-I; 1,1,-2 * invRoot 3,1; I,I,1,0]

noncomputable def obs4c : Matrix (Fin 4) (Fin 4) ℂ :=
  diagonal ![invRoot 6,invRoot 6,invRoot 6,-3 * invRoot 6]

/-- The numerical arrays in the statement of Theorems 1 and 2 are Hermitian. -/
theorem observables_hermitian :
    obs3a.IsHermitian ∧ obs3b.IsHermitian ∧ obs4a.IsHermitian ∧ obs4b.IsHermitian ∧
    obs4c.IsHermitian := by
  refine ⟨?_,?_,?_,?_,?_⟩ <;> apply Matrix.ext <;> intro i j <;>
    fin_cases i <;> fin_cases j <;>
    simp [obs3a,obs3b,obs4a,obs4b,obs4c,invRoot]

/-- The three-level dynamic matrix in (11). -/
noncomputable def multiplier3 (a : Fin 3 → ℝ) (t : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  let d (i : Fin 3) : ℂ := decayFactor (a i) t
  !![1,d 0,d 1; d 0,1,d 2; d 1,d 2,1]

/-- The six decays in (24). -/
noncomputable def multiplier4 (a : Fin 6 → ℝ) (t : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let d (i : Fin 6) : ℂ := decayFactor (a i) t
  !![1,d 0,d 1,d 2; d 0,1,d 3,d 4; d 1,d 3,1,d 5; d 2,d 4,d 5,1]

variable {n : ℕ}

/-- Mean of Q after multiplication by the dynamical matrix D in Eq. (3). -/
noncomputable def measureAt (D Q A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (Q * Matrix.of (fun i j => D i j * A i j)).trace

noncomputable def edge (Q A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) : ℂ :=
  Q i j * A j i + Q j i * A i j

noncomputable def modes3 (Q A : Matrix (Fin 3) (Fin 3) ℂ) : Fin 4 → ℂ :=
  ![∑ i, Q i i * A i i, edge Q A 0 1, edge Q A 0 2, edge Q A 1 2]

noncomputable def modes4 (Q A : Matrix (Fin 4) (Fin 4) ℂ) : Fin 7 → ℂ :=
  ![∑ i, Q i i * A i i, edge Q A 0 1, edge Q A 0 2, edge Q A 0 3,
    edge Q A 1 2, edge Q A 1 3, edge Q A 2 3]

/-- Eq. (15) for arbitrary qutrit observables. -/
theorem mean_eq15 (a : Fin 3 → ℝ) (t : ℝ) (Q A : Matrix (Fin 3) (Fin 3) ℂ) :
    measureAt (multiplier3 a t) Q A =
      reading (Fin.cons (0 : ℝ) a) (modes3 Q A) t := by
  simp [reading,measureAt,multiplier3,modes3,trace,mul_apply,Fin.sum_univ_succ,
    edge,decayFactor]
  ring

/-- Eq. (29) for arbitrary four-level observables. -/
theorem mean_eq29 (a : Fin 6 → ℝ) (t : ℝ) (Q A : Matrix (Fin 4) (Fin 4) ℂ) :
    measureAt (multiplier4 a t) Q A =
      reading (Fin.cons (0 : ℝ) a) (modes4 Q A) t := by
  simp [reading,measureAt,multiplier4,modes4,trace,mul_apply,Fin.sum_univ_succ,
    edge,decayFactor]
  ring

end

end QatlibQuantumMeasurement.Papers.DynDecohQST20
