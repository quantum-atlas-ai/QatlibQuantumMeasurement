module

public import QatlibQuantumMeasurement.Papers.HeraldedQST10.OpenBond
public import Mathlib.LinearAlgebra.Matrix.Hermitian

/-!
# Two commuting tests with a free boundary bond

The common two-site density is one quarter of the projection onto its
support. The two kernel projections commute, so the local overlap
parameter of the paper is zero. Their common kernel nevertheless
contains both orthogonal vectors.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10.EndBond

local notation "S" => Fin 2 × Fin 2
local notation "W" => (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ

/-- Four times the two-site density. -/
@[expose] public noncomputable def keep : Matrix (S × S) (S × S) ℂ :=
  Matrix.of fun x y => 4 * ∑ c, closed x.1 x.2 c * star (closed y.1 y.2 c)

private theorem entries (a b u v : S) :
    keep (a,b) (u,v) =
      if a.2 = b.1 ∧ u.2 = v.1 ∧ a.1 = u.1 ∧ b.2 = v.2 then 1/2 else 0 := by
  unfold keep
  simp only [of_apply]
  rw [Finset.sum_eq_single (b.2,a.1)]
  · have h : 4 * (r ^ 3 * star (r ^ 3)) = 1/2 := by
      rw [star_pow,rs,← mul_pow,rr]; norm_num
    simp only [closed_eq]
    split_ifs <;> first | exact h | simp; done | grind
  · intro c _ h
    have ne : ¬(a.2 = b.1 ∧ b.2 = c.1 ∧ c.2 = a.1) :=
      fun e => h (Prod.ext e.2.1.symm e.2.2)
    rw [closed_eq,ite_eq_right ne,zero_mul]
  · simp

private theorem apply_keep (a b : S) (f : S → S → ℂ) :
    ∑ u, ∑ v, keep (a,b) (u,v) * f u v =
      if a.2 = b.1 then (∑ i : Fin 2, f (a.1,i) (i,b.2))/2 else 0 := by
  by_cases h : a.2 = b.1
  · have aux (u : S) : ∑ v, keep (a,b) (u,v) * f u v =
        if a.1 = u.1 then (1/2) * f u (u.2,b.2) else 0 := by
      rw [Finset.sum_eq_single (u.2,b.2)]
      · simp [entries,h,ite_mul]
      · intro v _ hv
        have hn : ¬(a.2 = b.1 ∧ u.2 = v.1 ∧ a.1 = u.1 ∧ b.2 = v.2) :=
          fun e => hv (Prod.ext e.2.1.symm e.2.2.2.symm)
        rw [entries,ite_eq_right hn,zero_mul]
      · simp
    simp_rw [aux]
    simp [h,Fintype.sum_prod_type,← Finset.mul_sum,div_eq_inv_mul]
  · simp [entries,h]

/-- The two tested reductions agree as matrices. Their common support
projector is exactly four times the density, as certified by idempotence. -/
public theorem support_projector : keep.IsHermitian ∧ keep * keep = keep ∧
    ∀ b c u v, keep (b,c) (u,v) = 4 * ∑ a, closed a b c * star (closed a u v) := by
  refine ⟨?_,?_,fun b c u v => ?_⟩
  · apply Matrix.ext
    rintro ⟨a,b⟩ ⟨u,v⟩
    rw [conjTranspose_apply,entries,entries]
    split_ifs <;> first | simp; done | grind
  · ext ⟨a,b⟩ ⟨u,v⟩
    rw [mul_apply,Fintype.sum_prod_type]
    rw [apply_keep a b (fun x y => keep (x,y) (u,v))]
    simp [entries]
    split_ifs <;> first | norm_num; done | grind
  · have h (x y z : S) : closed x y z = closed y z x := by
      unfold closed
      rw [trace_mul_cycle,trace_mul_cycle]
    simp only [keep,of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [h x b c,h x u v]

@[expose] public noncomputable def first (f : W) : W := fun a b c =>
  f a b c - ∑ u, ∑ v, keep (a,b) (u,v) * f u v c

@[expose] public noncomputable def second (f : W) : W := fun a b c =>
  f a b c - ∑ u, ∑ v, keep (b,c) (u,v) * f a u v

private theorem F (f : W) (a b c : S) : first f a b c =
    f a b c - if a.2 = b.1 then (∑ i : Fin 2, f (a.1,i) (i,b.2) c)/2 else 0 := by
  rw [first,apply_keep a b (fun u v => f u v c)]

private theorem G (f : W) (a b c : S) : second f a b c =
    f a b c - if b.2 = c.1 then (∑ i : Fin 2, f a (b.1,i) (i,c.2))/2 else 0 := by
  rw [second,apply_keep b c (f a)]

/-- The open-chain local kernels commute and kill both states. -/
public theorem local_tests :
    (∀ f : W, first (first f) = first f ∧ second (second f) = second f ∧
      first (second f) = second (first f)) ∧
      first closed = 0 ∧ second closed = 0 ∧ first changed = 0 ∧ second changed = 0 := by
  constructor
  · intro f
    refine ⟨?_,?_,?_⟩ <;> funext a b c <;>
      simp only [F,G,Fin.sum_univ_two,ite_true] <;>
      split_ifs <;> ring
  · refine ⟨?_,?_,?_,?_⟩ <;> funext a b c <;>
      simp [F,G,changed,closed_eq] <;>
      split_ifs <;> first | ring1 | grind

end QatlibQuantumMeasurement.Papers.HeraldedQST10.EndBond
