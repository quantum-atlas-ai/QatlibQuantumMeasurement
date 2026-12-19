module

public import QatlibQuantumMeasurement.Papers.TTCrossQST22.PauliReadout
public import QatlibQuantumMeasurement.Papers.HanGuoWang22.LocalMaps
import Mathlib.Logic.Equiv.Prod

/-!
# Computational and Pauli tensors, Eqs. (8)–(14)

The local coefficient uses σ(y,x)/2 for the entry with indices (x,y).
The product of those normalizations is exactly the 2⁻ᴺ in Eq. (4).
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

open CSQST10 IncompLowRank15 HanGuoWang22

variable {n : ℕ} {J K : Type*} [Fintype J] [DecidableEq J]
  (B : J → Type*) [∀ j, Fintype (B j)] (l r : Fin n → J)

/-- Entries of the local map in (9)–(10). -/
@[expose] public noncomputable def localPauli (a : Fin 4) (p : Fin 2 × Fin 2) :=
  pauli1 a p.2 p.1 / 2

/-- Signs of the Y component use the trace ordering. -/
public theorem four_slices (A : Fin 2 × Fin 2 → ℂ) :
    let F := fun i => ∑ p, localPauli i p * A p
    F 0 = (A (0,0)+A (1,1))/2 ∧ F 1 = (A (0,1)+A (1,0))/2 ∧
      F 2 = I*(A (0,1)-A (1,0))/2 ∧ F 3 = (A (0,0)-A (1,1))/2 := by
  intro F
  simp [F,localPauli,pauli1,Fintype.sum_prod_type,Fin.sum_univ_two]
  ring_nf
  trivial

variable (W : Core B l r (Fin 2 × Fin 2))

/-- Eq. (8). Close the physical legs before summing the bond labels. -/
public theorem train_trace (ρ : Matrix (Basis n) (Basis n) ℂ)
    (h : ∀ x y, ρ x y = train B l r W (fun i => (x i,y i))) :
    ρ.trace = ∑ b : (j : J) → B j, ∏ i,
      (W i (b (l i)) (b (r i)) (0,0) + W i (b (l i)) (b (r i)) (1,1)) := by
  simp only [Matrix.trace,diag_apply,h,train]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [← Fintype.prod_sum (κ:=fun _ : Fin n => Fin 2)
    (fun i a => W i (b (l i)) (b (r i)) (a,a))]
  simp [Fin.sum_univ_two]

/-- Eqs. (9)–(10) give exactly (4), with no change of bond types. -/
public theorem train_pauli (ρ : Matrix (Basis n) (Basis n) ℂ)
    (h : ∀ x y, ρ x y = train B l r W (fun i => (x i,y i))) (a : Word n) :
    train B l r (physical B l r localPauli W) a = coeff ρ a := by
  rw [apply_local,coeff,← hsInner_eq_trace]
  unfold hsInner
  rw [← Fintype.sum_prod_type',Finset.sum_div]
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin n)
    (fun _ => Fin 2) (fun _ => Fin 2)) _ _ ?_
  intro x
  change _ = ρ (fun i => (x i).1) (fun i => (x i).2) *
    pauliWMat a (fun i => (x i).2) (fun i => (x i).1) / (2:ℂ)^n
  rw [h]
  simp only [localPauli,pauliWMat,pauliW,Finset.prod_div_distrib,Finset.prod_const,
    Finset.card_univ,Fintype.card_fin]
  ring

/-- Eq. (14). Each contraction over the four letters can be carried
out independently before contracting the doubled bond labels. -/
public theorem train_overlap [Fintype K] [DecidableEq K]
    (D : K → Type*) [∀ k, Fintype (D k)] (u v : Fin n → K)
    (G : Core B l r (Fin 4)) (H : Core D u v (Fin 4)) :
    ((synthesis (train B l r G))ᴴ * synthesis (train D u v H)).trace / (2:ℂ)^n =
    ∑ b : (j : J) → B j, ∑ c : (k : K) → D k, ∏ i : Fin n, ∑ a : Fin 4,
      star (G i (b (l i)) (b (r i)) a) * H i (c (u i)) (c (v i)) a := by
  rw [trace_pair]
  simp only [train,star_sum,star_prod,Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Fintype.prod_sum]
  simp only [Finset.prod_mul_distrib]

end QatlibQuantumMeasurement.Papers.TTCrossQST22
