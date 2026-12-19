module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Fintype.Prod

/-!
# The local operators in Scheme B, Eqs. (5)–(7)

The coefficients may use any sequence of eigenvalue estimates and
predicted expectations. The recursive update stays in the span of the
same translated local Pauli operators when initialized there. This
explains the local Hamiltonian representation, without postulating
convergence of the modified optimization in Section II.D.
-/

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

variable {I J : Type*} [Fintype J]

/-- One term per window and Pauli label, in the normalization of Eq. (6). -/
@[expose] public noncomputable def localExpansion (P : J → Matrix I I ℂ)
    (N : ℕ) (x : J → ℂ) : Matrix I I ℂ := ∑ j, (x j / 2^N) • P j

/-- Coordinates of the actual iterates for a zero initial matrix. -/
public theorem local_iterates_eq6 (P : J → Matrix I I ℂ) (N : ℕ)
    (p : J → ℂ) (δ eigen : ℕ → ℂ) (predicted : ℕ → J → ℂ) (Y : ℕ → Matrix I I ℂ)
    (h0 : Y 0 = 0)
    (h : ∀ t, Y (t+1) = Y t + δ t • (localExpansion P N p -
      localExpansion P N (fun j => eigen t * predicted t j))) :
    ∀ t, Y t = localExpansion P N (fun j =>
      ∑ k ∈ Finset.range t, δ k * (p j - eigen k * predicted k j)) := by
  intro t
  induction t with
  | zero => simp [h0,localExpansion]
  | succ t ih =>
    rw [h,ih]
    unfold localExpansion
    simp_rw [Finset.sum_range_succ,add_div,add_smul,Finset.sum_add_distrib]
    rw [← Finset.sum_sub_distrib,Finset.smul_sum]
    congr 1
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [← sub_smul,smul_smul,← sub_div,mul_div_assoc]

/-- Number of translated Pauli slots for fixed-size local records.
This counts expectation coordinates, not independent copies or sweeps. -/
public theorem local_record_count (N k : ℕ) (hk : 1 ≤ k) :
    Fintype.card (Fin (N+1-k) × Fin (4^k)) = (N+1-k)*4^k ∧
    Fintype.card (Fin (N+1-k) × Fin (4^k)) ≤ N * 4^k := by
  simp only [Fintype.card_prod,Fintype.card_fin,true_and]
  exact Nat.mul_le_mul_right _ (by omega)

end QatlibQuantumMeasurement.Papers.CramerMPS10
