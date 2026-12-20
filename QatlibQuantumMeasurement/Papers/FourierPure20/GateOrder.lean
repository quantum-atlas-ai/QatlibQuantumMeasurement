module

public import QatlibQuantumMeasurement.Papers.FourierPure20.Chain
import Mathlib.Tactic.FinCases

/-! ## Inverse blocks and the order of the two operations in Figs. 1 and 5

Computational readout after a permutation only changes output labels.
For two system qubits the two blocks on the auxiliary and last qubit
cannot observe a relative sign between the two first-qubit sectors.
-/

@[expose] public section
open Complex Matrix
namespace QatlibQuantumMeasurement.Papers.FourierPure20
noncomputable section

abbrev Block := Fin 4 → ℂ

def prepare (odd : Bool) (a b : ℂ) : Block :=
  if odd then ![0,0,a,b] else ![a,b,0,0]

/-- Adjoint in (10) before division by 2. -/
def inverseFour : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1,1,1; 1,-I,-1,I; 1,-1,1,-1; 1,I,-1,-I]

/-- Adjoint in (12) before division by √3. -/
def inverseThree : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,1,1,0; 1,slope,star slope,0; 1,star slope,slope,0; 0,0,0,(Real.sqrt 3 : ℂ)]

/-- Action of (10) on the two preparations after the required alignment. -/
theorem block_four (a b : ℂ) (odd : Bool) (j : Fin 4) :
    normSq ((inverseFour *ᵥ prepare odd a b) j) / 4 = fourRows odd a b j := by
  cases odd <;> fin_cases j <;>
    simp [inverseFour, prepare, fourRows, mulVec, dotProduct, Fin.sum_univ_succ] <;>
    ring_nf

/-- Action of (12), including the unused outcome of both D settings. -/
theorem block_three (a b : ℂ) (j : Fin 4) :
    normSq ((inverseThree *ᵥ prepare false a b) j) / 3 = threeRows a b j := by
  fin_cases j <;>
    simp [inverseThree, prepare, threeRows, mulVec, dotProduct, Fin.sum_univ_succ]

/-- The two canonical subvectors in a four-dimensional example. -/
def exampleState (tag : Bool) : Block :=
  if tag then ![1/2,1/2,-(1/2),-(1/2)] else ![1/2,1/2,1/2,1/2]

/-- A block followed by a permutation and computational readout, as
drawn. Select an arbitrary row through the output relabeling. -/
def drawn (U : Matrix (Fin 4) (Fin 4) ℂ) (anc : Bool)
    (π : Equiv.Perm (Bool × Fin 4)) (x : Block) (j : Bool × Fin 4) : ℝ :=
  let z := π j
  let input := if z.1 then prepare anc (x 2) (x 3) else prepare anc (x 0) (x 1)
  normSq ((U *ᵥ input) z.2)

/-- Both circuit families miss the same sign even allowing arbitrary
output relabeling, in contrast with the first shifted row of (3), (7). -/
theorem gate_order_counterexample :
    let x := exampleState false
    let y := exampleState true
    (∀ i, normSq (x i) = 1/4 ∧ normSq (y i) = 1/4) ∧
    (∀ U anc π, drawn U anc π x = drawn U anc π y) ∧
    fourRows true (x 1) (x 2) 0 ≠ fourRows true (y 1) (y 2) 0 ∧
    threeRows (x 1) (x 2) 0 ≠ threeRows (y 1) (y 2) 0 := by
  intro x y
  have neg (anc : Bool) : prepare anc (y 2) (y 3) = -prepare anc (x 2) (x 3) := by
    funext i
    cases anc <;> fin_cases i <;> simp [x,y,exampleState,prepare]
  refine ⟨?_,?_,?_⟩
  · intro i
    fin_cases i <;> norm_num [x,y,exampleState,normSq_div]
  · intro U anc π
    funext j
    unfold drawn
    dsimp only
    split
    · rw [neg, mulVec_neg, Pi.neg_apply, normSq_neg]
    · rfl
  · have h : (1:ℂ)/2 + 1/2 = 1 := by ring
    change normSq ((1:ℂ)/2 + 1/2)/4 ≠ normSq ((1:ℂ)/2 + -(1/2))/4 ∧
      normSq ((1:ℂ)/2 + 1/2)/3 ≠ normSq ((1:ℂ)/2 + -(1/2))/3
    rw [h,add_neg_cancel,normSq_one,normSq_zero]
    norm_num

end
end QatlibQuantumMeasurement.Papers.FourierPure20
