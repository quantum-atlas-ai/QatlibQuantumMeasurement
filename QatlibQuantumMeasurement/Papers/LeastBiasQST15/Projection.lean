module

public import QatlibQuantumMeasurement.Papers.FastSimple19.MutualReadout
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The ULIN projection and its lower bound

The source's measured set may have an arbitrary ordering. When a
single basis is missing, working in that basis makes the completion
a diagonal replacement.
-/

open Matrix Finset
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15

noncomputable section

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "I" => Fin (d+1)

/-- Linear inversion with a uniform completion for all missing bases. -/
@[expose] public def projection (E : I → Fin d → M) (S : Finset I) (X : M) :=
  ((1-(S.card:ℂ))/(d:ℂ)) • (1:M) +
    ∑ a ∈ S, ∑ i, (X * E a i).trace • E a i

private lemma mass {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (X : M) (hx : X.trace = 1) (a : I) : ∑ i, (X*E a i).trace = 1 := by
  rw [← trace_sum,← Matrix.mul_sum,(he.basis a).resolution,mul_one,hx]

/-- Equations (2.10)–(2.12) on every measured and missing basis. -/
public theorem read_projection {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hd : 0<d) (S : Finset I) (X : M) (hx : X.trace = 1) :
    (projection E S X).trace = 1 ∧ ∀ a i,
      (projection E S X * E a i).trace = if a ∈ S then (X * E a i).trace else (d:ℂ)⁻¹ := by
  have hn : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  constructor
  · simp only [projection,trace_add,trace_smul,trace_one,Fintype.card_fin,trace_sum,
      (show ∀ a i, (E a i).trace = 1 from fun a => (he.basis a).unitTrace),
      smul_eq_mul,mul_one,mass he X hx,sum_const,nsmul_eq_mul]
    field_simp
    ring
  intro a i
  have hb (b : I) :
      (∑ j, (X*E b j).trace * (E b j * E a i).trace) =
      (d:ℂ)⁻¹ + if b=a then (X*E a i).trace - (d:ℂ)⁻¹ else 0 := by
    by_cases h : b=a
    · subst b;simp [(he.basis a).overlap]
    · simp [he.cross b a h,h,← sum_mul,mass he X hx]
  simp only [projection,add_mul,Matrix.smul_mul,one_mul,Finset.sum_mul,trace_add,
    trace_smul,trace_sum,smul_eq_mul,(he.basis a).unitTrace,hb,sum_add_distrib]
  by_cases ha : a ∈ S <;> simp [ha,div_eq_mul_inv] <;> ring

/-- Reapplying the rule leaves it unchanged. With all d+1 bases it
recovers X. -/
public theorem projection_laws {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hd : 0<d) (S : Finset I) (X : M) (hx : X.trace = 1) :
    projection E S (projection E S X) = projection E S X ∧
    projection E univ X = X := by
  have h := read_projection he hd S X hx
  constructor
  · apply FastSimple19.mutual_complete he hd
    intro a i
    rw [(read_projection he hd S _ h.1).2,h.2]
    by_cases ha : a ∈ S <;> simp [ha]
  · apply FastSimple19.mutual_complete he hd
    intro a i
    rw [(read_projection he hd univ X hx).2,ite_eq_left (mem_univ a)]

private lemma pairing (E : I → Fin d → M) (S : Finset I) (X Y : M) (hy : Y.trace=1) :
    (projection E S X * Y).trace = (1-(S.card:ℂ))/(d:ℂ) +
      ∑ a ∈ S, ∑ i, (X*E a i).trace * (Y*E a i).trace := by
  simp only [projection,add_mul,Matrix.smul_mul,one_mul,Finset.sum_mul,trace_add,trace_smul,
    trace_sum,hy,smul_eq_mul,mul_one]
  simp_rw [fun a i => trace_mul_comm (E a i) Y]

/-- Equations (2.15) and (3.23). The lower bound holds against every
test density operator. -/
public theorem lower_bound (E : I → Fin d → M) (S : Finset I) (X Y : M)
    (he : ∀ a i, (E a i).PosSemidef) (hx : X.trace=1) (hy : Y.trace=1)
    (hX : X.PosSemidef) (hY : Y.PosSemidef) :
    (projection E S X * Y).trace = (X * projection E S Y).trace ∧
    (1-(S.card:ℝ))/(d:ℝ) ≤ (projection E S X * Y).trace.re := by
  rw [pairing E S X Y hy]
  constructor
  · rw [trace_mul_comm,pairing E S Y X hx]
    simp [mul_comm]
  · rw [Complex.add_re,Complex.re_sum]
    have ha : ((1-(S.card:ℂ))/(d:ℂ)).re = (1-(S.card:ℝ))/(d:ℝ) := by
      exact_mod_cast (Complex.ofReal_re ((1-(S.card:ℝ))/(d:ℝ)))
    rw [ha]
    apply le_add_of_nonneg_right
    refine sum_nonneg fun a _ => ?_
    rw [Complex.re_sum]
    refine sum_nonneg fun i _ => ?_
    obtain ⟨ha,hb⟩ := FirstOrder10.trace_mul_posSemidef_re_nonneg hX (he a i)
    obtain ⟨hc,_⟩ := FirstOrder10.trace_mul_posSemidef_re_nonneg hY (he a i)
    rw [Complex.mul_re,hb,zero_mul,sub_zero]
    exact mul_nonneg ha hc

/-- Uniform completion when the omitted setting is the computational basis. -/
public theorem omit_one {E : I → Fin d → M} (he : FastSimple19.Mutual E) (hd : 0<d)
    (a : I) (ha : ∀ i, E a i = single i i 1) (X : M) (hx : X.trace = 1) :
    ∀ i j, projection E (univ.erase a) X i j = if i=j then (d:ℂ)⁻¹ else X i j := by
  have hf := (projection_laws he hd univ X hx).2
  let S := (univ : Finset I).erase a
  have hh : (univ : Finset I).card = S.card + 1 :=
    (Finset.card_erase_add_one (mem_univ a)).symm
  unfold projection at hf
  rw [hh,← sum_erase_add _ _ (mem_univ a)] at hf
  intro i j
  have ht := congrArg (fun Z : M => Z i j) hf
  simp only [ha,Matrix.add_apply,Matrix.smul_apply,one_apply,smul_eq_mul,Nat.cast_add,Nat.cast_one,
    Matrix.sum_apply,Matrix.trace_mul_single] at ht
  by_cases h : i=j
  · subst j
    rw [ite_eq_left rfl]
    simp [Matrix.single_apply,-Finset.sum_erase_eq_sub] at ht
    simp only [projection,Matrix.add_apply,Matrix.smul_apply,one_apply,ite_true,smul_eq_mul,
      mul_one,Matrix.sum_apply,div_eq_mul_inv]
    simp only [S,div_eq_mul_inv] at ht
    linear_combination ht
  · have hd (k : Fin d) : ¬(k=i ∧ k=j) := fun he => h (he.1.symm.trans he.2)
    simp [h,hd] at ht
    simpa [projection,h,Matrix.one_apply,S,Matrix.sum_apply] using ht

end
end QatlibQuantumMeasurement.Papers.LeastBiasQST15
