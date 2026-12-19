module

public import QatlibQuantumMeasurement.Papers.HeraldedQST10.ParentHamiltonianGap

/-!
# The second stage of H-MPS

For a supplied candidate, Eq. (4) defines a concrete matrix to be
factorized. Its row is a pair of blocked site indices and its column
is a matrix unit on the virtual space. This calculation does not model
a variational optimizer or the bit complexity of numerical SVD.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10

variable {d D : ℕ}

/-- Matrix elements of Γ in the matrix-unit basis. -/
public theorem gamma_matrix_unit (A B : Fin d → Matrix (Fin D) (Fin D) ℂ)
    (u v : Fin D) (x y : Fin d) :
    twoSiteMap A B (Matrix.single u v 1) (x,y) =
      ∑ k, A x v k * B y k u := by
  rw [twoSiteMap,Matrix.mul_assoc,trace_single_mul,one_smul,Matrix.mul_apply]

/-- Forming the Γ matrices by the displayed sums uses one multiplication
per tuple. Each nearest-neighbor test acts on two sites and each overlap
on three. At fixed block dimension d, the number of entries and the
cost of filling the Γ matrices are linear in n. -/
public theorem local_work (n : ℕ) (hd : D ≤ d) :
    let Γ := Fin (n-1) × (Fin d × Fin d) × (Fin D × Fin D)
    let H := Fin (n-1) × Fin (d^2) × Fin (d^2)
    let W := Fin (n-2) × Fin (d^3) × Fin (d^3)
    Fintype.card (Γ × Fin D) = (n-1) * d^2 * D^3 ∧
    Fintype.card Γ + Fintype.card H + Fintype.card W ≤ n * (2*d^4 + d^6) := by
  dsimp only
  simp only [Fintype.card_prod,Fintype.card_fin]
  constructor
  · ring
  · calc
      _ ≤ n * (d*d*(d*d)) + n * (d^2*d^2) + n * (d^3*d^3) := by gcongr <;> omega
      _ = n * (2*d^4 + d^6) := by ring

/-- Local processing of the given candidate, with fixed decompositions
charged at their supplied local costs. The two-site computations are done
n−1 times and the three-site overlap spectrum n−2 times. -/
public theorem certification_budget (n : ℕ)
    (pairCost : Fin (n-1) → ℕ) (tripleCost : Fin (n-2) → ℕ)
    {C₂ C₃ : ℕ} (hc : ∀ i, pairCost i ≤ C₂) (ht : ∀ i, tripleCost i ≤ C₃) :
    (∑ i, pairCost i) + (∑ j, tripleCost j) ≤ n * (C₂+C₃) := by
  have hpair := Finset.sum_le_card_nsmul Finset.univ pairCost C₂ (fun i _ => hc i)
  have htriple := Finset.sum_le_card_nsmul Finset.univ tripleCost C₃ (fun i _ => ht i)
  simp only [Finset.card_univ,Fintype.card_fin,smul_eq_mul] at hpair htriple
  apply (Nat.add_le_add hpair htriple).trans
  rw [Nat.mul_add]
  gcongr <;> omega

end QatlibQuantumMeasurement.Papers.HeraldedQST10
