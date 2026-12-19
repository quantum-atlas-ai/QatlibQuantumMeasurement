module

public import QatlibQuantumMeasurement.Papers.OptTwoQubit14.Readout
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.FinCases

/-!
# The twelve local and four joint observables

Each transition is the half-difference of two orthogonal ray
projectors. The labels in a pair differ in one bit for local
measurements, and in both bits for the Bell measurements.
-/

open Matrix Complex Finset
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.OptTwoQubit14
noncomputable section
local notation "T" => Matrix (Fin 4) (Fin 4) ℂ

/-- The twelve pairs in (20) and (21), including their phases. -/
@[expose] public def pairLabel : Fin 12 → Fin 4 × Fin 4 × ℂ :=
  ![(0,1,1),(0,1,I),(0,2,1),(0,2,I),(2,3,1),(2,3,I),
    (1,3,1),(1,3,I),(1,2,1),(1,2,I),(0,3,1),(0,3,I)]

/-- The corresponding vector up to normalization. -/
@[expose] public def ket (i j : Fin 4) (z : ℂ) : Fin 4 → ℂ :=
  Pi.single i 1 + Pi.single j z

/-- Normalized ray projector when i≠j and |z|=1. -/
@[expose] public def ray (i j : Fin 4) (z : ℂ) : T :=
  (1/2:ℝ) • vecMulVec (ket i j z) (star (ket i j z))

/-- A single pure outcome. -/
@[expose] public def outcome (X : T) : Prop := X.PosSemidef ∧ X.trace = 1 ∧ X*X=X

private lemma unit (i j : Fin 4) (h : i ≠ j) (z w : ℂ) :
    star (ket i j z) ⬝ᵥ ket i j w = 1 + star z * w := by
  simp [ket,dotProduct_add,dotProduct_single,h,h.symm]

private lemma single_ray (i j : Fin 4) (h : i ≠ j) (z : ℂ) (hu : star z*z=1) :
    outcome (ray i j z) := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2),?_,?_⟩
  · rw [ray,trace_smul,trace_vecMulVec,dotProduct_comm,unit i j h,hu]
    norm_num [Complex.real_smul]
  · unfold ray
    rw [Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,unit i j h,hu]
    ext a b
    simp [vecMulVec_apply,Complex.real_smul]
    ring

private lemma split_ray (i j : Fin 4) (z : ℂ) :
    transition i j z = (1/2:ℝ) • (ray i j z - ray i j (-z)) := by
  ext a b
  simp [transition,Matrix.single_apply,ray,vecMulVec_apply,ket,Pi.single_apply,Complex.real_smul,
    eq_comm (a:=i),eq_comm (a:=j),ite_and]
  split_ifs <;> ring

/-- The twelve spectral differences underlying Tables II and III. -/
public theorem transition_outcomes (k : Fin 12) :
    let (i,j,z) := pairLabel k
    i ≠ j ∧ star z*z = 1 ∧
    gpo ⟨4+k.val,by omega⟩ = (1/2:ℝ) • (ray i j z - ray i j (-z)) ∧
    outcome (ray i j z) ∧ outcome (ray i j (-z)) ∧ ray i j z * ray i j (-z) = 0 ∧
    ((i.val/2 = j.val/2 ∨ i.val%2 = j.val%2) ↔ k.val < 8) := by
  obtain ⟨i,j,z,h⟩ : ∃ i j z, pairLabel k = (i,j,z) :=
    ⟨_,_,_,rfl⟩
  have hpair : i ≠ j ∧ star z*z=1 ∧ gpo ⟨4+k.val,by omega⟩ = transition i j z ∧
      ((i.val/2=j.val/2 ∨ i.val%2=j.val%2) ↔ k.val<8) := by
    fin_cases k <;> simp [pairLabel] at h <;> obtain ⟨rfl,rfl,rfl⟩ := h <;>
      norm_num [Complex.I_mul_I] <;> rfl
  obtain ⟨hne,hu,ht,hb⟩ := hpair
  rw [h]
  refine ⟨hne,hu,ht.trans (split_ray i j z),single_ray i j hne z hu,
    single_ray i j hne (-z) (by simpa using hu),?_,hb⟩
  rw [ray,ray,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,unit i j hne,mul_neg,hu]
  simp

/-- Four computational outcomes, eight local transitions and four Bell
transitions. The disjoint sum counts the spectral projectors used. -/
public theorem readout_counts :
    (∀ i : Fin 4, gpo ⟨i.val,by omega⟩ = single i i 1 ∧ outcome (gpo ⟨i.val,by omega⟩)) ∧
    (univ.filter (fun k : Fin 12 => k.val<8)).card + 4 = 12 ∧
    (univ.filter (fun k : Fin 12 => 8≤k.val)).card = 4 ∧
    Fintype.card (Fin 4 ⊕ (Fin 12 × Bool)) = 28 := by
  refine ⟨fun i => ?_,by decide,by decide,by simp⟩
  have he : gpo ⟨i.val,by omega⟩ = single i i 1 := by fin_cases i <;> rfl
  rw [he]
  refine ⟨rfl,?_,by simp,by simp⟩
  have h : (single i i 1 : T) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
    ext a b
    simp [vecMulVec_apply,Matrix.single_apply,Pi.single_apply,eq_comm (a:=i),ite_and]
    split_ifs <;> rfl
  rw [h];exact posSemidef_vecMulVec_self_star _

end
end QatlibQuantumMeasurement.Papers.OptTwoQubit14
