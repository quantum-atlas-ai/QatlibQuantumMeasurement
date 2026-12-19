module

public import QatlibQuantumMeasurement.Papers.FastSimple19.FastSimpleProjection
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Complete mutually unbiased data in Proposition III.2

The projector overlaps imply informational completeness. The defect
of the usual reconstruction formula is an idempotent endomorphism of
the matrix space whose trace is zero.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.FastSimple19

variable {d : ℕ}

local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- Exactly the trace identities for a basis of rank-one projectors. -/
public structure BasisData (E : Fin d → M) : Prop where
  resolution : ∑ i, E i = (1 : M)
  unitTrace : ∀ i, (E i).trace = 1
  overlap : ∀ i j, (E i * E j).trace = if i = j then 1 else 0

/-- Distinct bases have constant transition probabilities. -/
public structure Mutual (E : Fin (d+1) → Fin d → M) : Prop where
  basis : ∀ a, BasisData (E a)
  cross : ∀ a b, a ≠ b → ∀ i j, (E a i * E b j).trace = (d : ℂ)⁻¹

private noncomputable def evaluation (A : M) : M →ₗ[ℂ] ℂ where
  toFun X := (X * A).trace
  map_add' _ _ := by rw [Matrix.add_mul,trace_add]
  map_smul' _ _ := by simp

private noncomputable def defect (E : Fin (d+1) → Fin d → M) : M →ₗ[ℂ] M :=
  LinearMap.id + (traceLinearMap (Fin d) ℂ ℂ).smulRight (1 : M) -
    ∑ a, ∑ i, (evaluation (E a i)).smulRight (E a i)

private theorem defect_eq (E : Fin (d+1) → Fin d → M) (X : M) :
    defect E X = X + X.trace • (1 : M) -
      ∑ a, ∑ i, (X * E a i).trace • E a i := by
  simp [defect,evaluation,LinearMap.sum_apply]

private theorem defect_zero_on_kernel {E : Fin (d+1) → Fin d → M} (he : Mutual E)
    {X : M} (h : ∀ a i, (X * E a i).trace = 0) : defect E X = X := by
  have ht : X.trace = 0 := by
    have h0 := (he.basis 0).resolution
    calc
      _ = (X * ∑ i, E 0 i).trace := by rw [h0,Matrix.mul_one]
      _ = 0 := by simp [Matrix.mul_sum,trace_sum,h]
  simp [defect_eq,h,ht]

private theorem defect_kernel {E : Fin (d+1) → Fin d → M} (he : Mutual E)
    (hd : 0 < d) (X : M) (b : Fin (d+1)) (j : Fin d) :
    (defect E X * E b j).trace = 0 := by
  have dn : (d : ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  have blocks (a : Fin (d+1)) :
      ∑ i, (X * E a i).trace * (E a i * E b j).trace =
        if a = b then (X * E b j).trace else X.trace * (d : ℂ)⁻¹ := by
    by_cases hab : a = b
    · subst a
      simp [(he.basis b).overlap]
    · simp only [ite_eq_right hab,he.cross _ _ hab]
      rw [← Finset.sum_mul,← trace_sum,← Matrix.mul_sum,(he.basis a).resolution,Matrix.mul_one]
  rw [defect_eq,Matrix.sub_mul,Matrix.add_mul,Matrix.smul_mul,Matrix.one_mul,
    trace_sub,trace_add,trace_smul,(he.basis b).unitTrace,smul_eq_mul,mul_one]
  simp only [Matrix.sum_mul,trace_sum,Matrix.smul_mul,trace_smul,smul_eq_mul,blocks]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
  rw [Finset.sum_congr (s₁ := Finset.univ.erase b) (s₂ := Finset.univ.erase b)
    rfl (g := fun _ => X.trace * (d : ℂ)⁻¹)
    (fun i hi => ite_eq_right (Finset.mem_erase.mp hi).1)]
  simp [Finset.card_erase_of_mem]
  field_simp
  ring

/-- The d+1 mutually unbiased blocks separate every matrix. -/
public theorem mutual_complete {E : Fin (d+1) → Fin d → M} (he : Mutual E)
    (hd : 0 < d) {X Y : M} (h : ∀ a i, (X * E a i).trace = (Y * E a i).trace) :
    X = Y := by
  have hid : IsIdempotentElem (defect E) := by
    apply LinearMap.ext
    intro A
    exact defect_zero_on_kernel he (defect_kernel he hd A)
  have ht : LinearMap.trace ℂ M (defect E) = 0 := by
    unfold defect
    rw [map_sub,map_add,LinearMap.trace_id,LinearMap.trace_smulRight]
    simp only [map_sum, LinearMap.trace_smulRight]
    have eval (a : Fin (d+1)) (i : Fin d) : evaluation (E a i) (E a i) = 1 := by
      change (E a i * E a i).trace = 1
      rw [(he.basis a).overlap,ite_eq_left rfl]
    simp [eval,Module.finrank_matrix,traceLinearMap]
    ring
  have heq := (LinearMap.IsIdempotentElem.trace_eq_zero_iff hid).mp ht
  have hxy := defect_zero_on_kernel he (X := X-Y) (fun a i => by
    rw [Matrix.sub_mul,trace_sub,h,sub_self])
  rw [heq,LinearMap.zero_apply] at hxy
  exact sub_eq_zero.mp hxy.symm

end QatlibQuantumMeasurement.Papers.FastSimple19
