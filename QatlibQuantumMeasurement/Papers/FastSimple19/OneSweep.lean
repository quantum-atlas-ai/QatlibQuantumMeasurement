module

public import QatlibQuantumMeasurement.Papers.FastSimple19.MutualReadout

/-!
# Equations (3), (4), (6) and Proposition III.2

Inside a basis the projectors are orthogonal. Across mutually unbiased
bases the overlap is constant, so the sum of the changes to a trace-one
input does not disturb a previously imposed basis.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.FastSimple19

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- Full compatible update for one rank-one projective basis. -/
@[expose] public noncomputable def basisUpdate (E : Fin d → M) (T X : M) : M :=
  X + ∑ i, ((T-X) * E i).trace • E i

private theorem orthogonal_sum {E : Fin d → M} (he : BasisData E) (T X : M)
    {l : List (Fin d)} (hl : l.Nodup) :
    pioSeq E (fun i => (T * E i).trace) l X =
      X + ∑ i ∈ l.toFinset, ((T-X) * E i).trace • E i := by
  induction l with
  | nil => simp [pioSeq]
  | cons j l ih =>
    obtain ⟨hj,hn⟩ := List.nodup_cons.mp hl
    let W := ∑ i ∈ l.toFinset, ((T-X) * E i).trace • E i
    have hW : (W * E j).trace = 0 := by
      unfold W
      rw [Matrix.sum_mul,trace_sum]
      apply Finset.sum_eq_zero
      intro i hi
      have hne : i ≠ j := fun h => hj (h ▸ List.mem_toFinset.mp hi)
      rw [Matrix.smul_mul,trace_smul,he.overlap,ite_eq_right hne,smul_zero]
    change pio (E j) _ (pioSeq E _ l X) = _
    rw [ih hn,List.toFinset_cons,Finset.sum_insert (by simpa using hj)]
    change pio (E j) _ (X + W) = X + (_ + W)
    rw [pio,Matrix.add_mul,trace_add,hW,add_zero,he.overlap,ite_eq_left rfl,
      div_one,Matrix.sub_mul,trace_sub]
    abel

/-- Full composition in Eq. (3). The sum of update increments in Eq. (4)
is exact when the repeated copies of the input are removed. -/
public theorem basis_update_eq {E : Fin d → M} (he : BasisData E) (T X : M)
    {l : List (Fin d)} (hl : l.Nodup) (hall : ∀ i, i ∈ l) :
    pioSeq E (fun i => (T * E i).trace) l X = basisUpdate E T X := by
  have hu : l.toFinset = Finset.univ := by ext i; simp [hall]
  rw [orthogonal_sum he T X hl,hu,basisUpdate]

private theorem basis_current {E : Fin d → M} (he : BasisData E) (T X : M) (j : Fin d) :
    (basisUpdate E T X * E j).trace = (T * E j).trace := by
  simp [basisUpdate,Matrix.add_mul,Matrix.sum_mul,trace_sum,he.overlap,
    Matrix.sub_mul,trace_sub]

private theorem basis_trace {E : Fin d → M} (he : BasisData E) (T X : M) :
    (basisUpdate E T X).trace = T.trace := by
  simp only [basisUpdate,trace_add,trace_sum,trace_smul,smul_eq_mul,he.unitTrace,mul_one]
  rw [← trace_sum,← Matrix.mul_sum,he.resolution,Matrix.mul_one,trace_sub]
  abel

private theorem basis_previous {E : Fin d → M} (he : BasisData E) {T X : M}
    (ht : X.trace = T.trace) (F : M) {c : ℂ} (h : ∀ i, (E i * F).trace = c) :
    (basisUpdate E T X * F).trace = (X * F).trace := by
  simp only [basisUpdate,Matrix.add_mul,Matrix.sum_mul,trace_add,trace_sum,
    Matrix.smul_mul,trace_smul,smul_eq_mul,h]
  rw [← Finset.sum_mul,← trace_sum,← Matrix.mul_sum,he.resolution,Matrix.mul_one,
    trace_sub,ht,sub_self,zero_mul,add_zero]

private theorem compose {E F : Fin d → M} (he : BasisData E) {T X : M}
    (ht : X.trace = T.trace) {c : ℂ} (h : ∀ i j, (E i * F j).trace = c) :
    basisUpdate F T (basisUpdate E T X) = basisUpdate E T X + basisUpdate F T X - X := by
  have hu (j : Fin d) :
      ((T - basisUpdate E T X) * F j).trace = ((T-X) * F j).trace := by
    rw [Matrix.sub_mul,trace_sub,Matrix.sub_mul,trace_sub,
      basis_previous he ht (F j) (fun i => h i j)]
  change basisUpdate E T X + (∑ j, ((T - basisUpdate E T X) * F j).trace • F j) =
    basisUpdate E T X + (X + (∑ j, ((T-X) * F j).trace • F j)) - X
  simp_rw [hu]
  abel

/-- Proposition III.1, for entire bases (rather than individual pairs
with zero overlap). Trace equality is what cancels the constant overlap. -/
public theorem unbiased_eq6 {E F : Fin d → M} (he : BasisData E) (hf : BasisData F)
    {T X : M} (ht : X.trace = T.trace)
    (h : ∀ i j, (E i * F j).trace = (d : ℂ)⁻¹) :
    basisUpdate F T (basisUpdate E T X) = basisUpdate E T (basisUpdate F T X) ∧
      basisUpdate F T (basisUpdate E T X) = basisUpdate E T X + basisUpdate F T X - X := by
  have h' (i j : Fin d) : (F i * E j).trace = (d : ℂ)⁻¹ := by
    rw [Matrix.trace_mul_comm, h]
  exact ⟨by rw [compose he ht h,compose hf ht h',add_comm],compose he ht h⟩

/-- Proposition III.2. A sweep of all d+1 unbiased bases exactly
reconstructs the generator in any order from a seed of equal trace. -/
public theorem mutual_one_sweep {E : Fin (d+1) → Fin d → M} (he : Mutual E)
    (hd : 0 < d) {T X : M} (ht : X.trace = T.trace)
    (l : List (Fin (d+1))) (hl : ∀ a, a ∈ l) :
    l.foldr (fun a => basisUpdate (E a) T) X = T := by
  let run := fun s : List (Fin (d+1)) => s.foldr (fun a => basisUpdate (E a) T) X
  have good (s : List (Fin (d+1))) : (run s).trace = T.trace ∧
      ∀ a ∈ s, ∀ j, (run s * E a j).trace = (T * E a j).trace := by
    induction s with
    | nil => exact ⟨ht,by simp⟩
    | cons a s ih =>
      refine ⟨basis_trace (he.basis a) T (run s),fun b hb j => ?_⟩
      by_cases e : a = b
      · subst b
        exact basis_current (he.basis a) T (run s) j
      · exact (basis_previous (he.basis a) ih.1 _ (fun i => he.cross a b e i j)).trans
          (ih.2 b ((List.mem_cons.mp hb).resolve_left (Ne.symm e)) j)
  exact mutual_complete he hd (fun a => (good l).2 a (hl a))

/-- Eq. (A8) for any informationally complete trace-orthogonal family
with nonzero self-pairings, including orthogonal Hermitian Pauli strings. -/
public theorem orthogonal_one_sweep {ι : Type*} {E : ι → M}
    (hn : ∀ i, (E i * E i).trace ≠ 0)
    (ho : ∀ i j, i ≠ j → (E i * E j).trace = 0)
    (hic : Function.Injective (fun X => fun i => (X * E i).trace))
    (T X : M) (l : List ι) (hl : ∀ i, i ∈ l) :
    pioSeq E (fun i => (T * E i).trace) l X = T := by
  let p := fun i => (T * E i).trace
  have H (s : List ι) : ∀ i ∈ s, (pioSeq E p s X * E i).trace = p i := by
    induction s with
    | nil => simp
    | cons j s ih =>
      intro i hi
      change (pio (E j) (p j) (pioSeq E p s X) * E i).trace = p i
      by_cases h : j = i
      · subst j; exact pio_imposes _ _ _ (hn i)
      · rw [pio,Matrix.add_mul,Matrix.smul_mul,trace_add,trace_smul,ho j i h,smul_zero,
          add_zero]
        exact ih i ((List.mem_cons.mp hi).resolve_left (Ne.symm h))
  exact hic (funext fun i => H l i (hl i))

end QatlibQuantumMeasurement.Papers.FastSimple19
