module

public import QatlibQuantumMeasurement.Papers.PureUDA23.ProductUDA
import Mathlib.Data.Finset.Card

@[expose] public section

/-!
# Grouped marginals in Theorem 1 and Lemma 4

A party label records a block of physical tensor factors. Measuring a
block subset amounts to tracing out its full complement. The choice of
labels covers disjoint systems, pairwise Kronecker products and partial
pairings, without changing the coordinates of the density matrix.
-/

namespace QatlibQuantumMeasurement.Papers.PureUDA23

open Matrix
open scoped ComplexOrder Kronecker
noncomputable section

universe u

variable {I J K : Type*}
  [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  {α : I → Type u} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  {β : J → Type u} [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

local notation "M" a => Matrix (MultiBasis a) (MultiBasis a) ℂ

def block (g : I → K) (S : Finset K) := Finset.univ.filter (fun i => g i ∈ S)

def GroupedUDA (g : I → K) (k : ℕ) (ρ : M α) : Prop :=
  IsDensityState ρ ∧ ∀ σ : M α, IsDensityState σ →
    (∀ S : Finset K, S.card = k → reducedState (block g S) σ = reducedState (block g S) ρ) →
    σ = ρ

variable {k : ℕ} {g : I → K}

private theorem raw_data {σ ρ : M α} (hk : k ≤ Fintype.card K)
    (h : ∀ S : Finset K, S.card = k → reducedState (block g S) σ = reducedState (block g S) ρ)
    (T : Finset I) (ht : T.card = k) : reducedState T σ = reducedState T ρ := by
  obtain ⟨S,hS,_,hc⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ (T.image g)) (Finset.card_image_le.trans ht.le) (by simpa using hk)
  apply reducedState_eq_of_subset _ (h S hc)
  intro i hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,hS (Finset.mem_image_of_mem g hi)⟩

variable {f : I ⊕ J → K} {A : M α} {B : M β}

/-- Theorem 1(ii,iii) for any placement of the pairs. -/
theorem additivity_grouped (f : I ⊕ J → K) (hk : k ≤ Fintype.card K)
    (ha : IsKUDA k A) (hb : IsKUDA k B) (hp : IsPureState A ∨ IsPureState B) :
    GroupedUDA f k (disjointTensor A B) := by
  obtain ⟨hd,hu⟩ := additivity_tensor ha hb hp
  exact ⟨hd,fun σ hs he => hu σ hs (raw_data hk he)⟩

/-- Corollary 1(ii,iii), allowing different marginal orders. -/
theorem additivity_grouped_max (f : I ⊕ J → K) {r s : ℕ}
    (hr : r ≤ Fintype.card I) (hs : s ≤ Fintype.card J)
    (hk : max r s ≤ Fintype.card K)
    (ha : IsKUDA r A) (hb : IsKUDA s B) (hp : IsPureState A ∨ IsPureState B) :
    GroupedUDA f (max r s) (disjointTensor A B) := by
  obtain ⟨hd,hu⟩ := additivity_tensor_max hr hs ha hb hp
  exact ⟨hd,fun σ he hm => hu σ he (raw_data hk hm)⟩

private theorem relabel_density {X Y : Type*} [Fintype X] [Fintype Y]
    [DecidableEq X] [DecidableEq Y] {R : Matrix X X ℂ} (e : Y ≃ X)
    (h : IsDensityState R) : IsDensityState (R.submatrix e e) := by
  refine ⟨h.1.submatrix _,?_⟩
  exact (e.sum_comp (fun x => R x x)).trans h.2

/-- A correction must preserve positivity as well as all marginals. -/
def Admissible (f : I ⊕ J → K) (k : ℕ) (A : M α) (B : M β)
    (χ : M (sumLocalBasis α β)) : Prop :=
  (disjointTensor A B + χ).PosSemidef ∧ χ.trace = 0 ∧
    leftReduction χ = 0 ∧ rightReduction χ = 0 ∧
    ∀ S : Finset K, S.card = k → reducedState (block f S) χ = 0

private theorem red_sub (T : Finset I) (σ ρ : M α) :
    reducedState T (σ - ρ) = reducedState T σ - reducedState T ρ := by
  ext
  simp [reducedState,partialTraceRight,Finset.sum_sub_distrib]

/-- Lemma 4. Compatibility is precisely the positivity-constrained
correlation decomposition for both ordinary and paired products. -/
theorem compatible_iff (f : I ⊕ J → K) (hk : k ≤ Fintype.card K)
    (ha : IsKUDA k A) (hb : IsKUDA k B) (σ : M (sumLocalBasis α β)) :
    (IsDensityState σ ∧ ∀ S : Finset K, S.card = k →
      reducedState (block f S) σ = reducedState (block f S) (disjointTensor A B)) ↔
    Admissible f k A B (σ - disjointTensor A B) := by
  let e := disjointEquiv α β
  have ht : IsDensityState (disjointTensor A B) :=
    relabel_density e (isDensityState_kronecker ha.1 hb.1)
  unfold Admissible
  rw [add_sub_cancel, trace_sub, ht.2, sub_eq_zero]
  simp only [red_sub,sub_eq_zero]
  constructor
  · rintro ⟨hs,h⟩
    have hd := raw_data hk h
    have hh := relabel_density e.symm hs
    have he : (disjointTensor A B).submatrix e.symm e.symm = A ⊗ₖ B := by
      ext x y
      simp [disjointTensor,e]
    have hl : leftReduction (disjointTensor A B) = A := by
      unfold leftReduction
      rw [he]
      exact partialTraceRight_kronecker A hb.1.2
    have hr : rightReduction (disjointTensor A B) = B := by
      unfold rightReduction
      rw [he]
      exact partialTraceLeft_kronecker ha.1.2 B
    have h1 : leftReduction σ = leftReduction (disjointTensor A B) := by
      rw [hl]
      refine ha.2 _ (isDensityState_partialTraceRight hh) fun S hS => ?_
      have hh' := reducedState_leftReduction_eq S (hd (S.map Function.Embedding.inl) (by simp [hS]))
      rwa [hl] at hh'
    have h2 : rightReduction σ = rightReduction (disjointTensor A B) := by
      rw [hr]
      refine hb.2 _ (isDensityState_partialTraceLeft hh) fun S hS => ?_
      have hh' := reducedState_rightReduction_eq S (hd (S.map Function.Embedding.inr) (by simp [hS]))
      rwa [hr] at hh'
    refine ⟨hs.1,hs.2,?_,?_,h⟩
    · rw [← sub_eq_zero] at h1
      convert h1 using 1
      ext
      simp [leftReduction,partialTraceRight,Finset.sum_sub_distrib]
    · rw [← sub_eq_zero] at h2
      convert h2 using 1
      ext
      simp [rightReduction,partialTraceLeft,Finset.sum_sub_distrib]
  · exact fun h => ⟨⟨h.1,h.2.1⟩,h.2.2.2.2⟩

/-- The criterion just after Lemma 4. -/
theorem uniqueness_iff (f : I ⊕ J → K) (hk : k ≤ Fintype.card K)
    (ha : IsKUDA k A) (hb : IsKUDA k B) :
    GroupedUDA f k (disjointTensor A B) ↔ ∀ χ, Admissible f k A B χ → χ = 0 := by
  constructor
  · intro hu χ hc
    have he := (compatible_iff f hk ha hb (χ + disjointTensor A B)).mpr (by simpa using hc)
    exact add_right_cancel (show χ + disjointTensor A B = 0 + disjointTensor A B by
      rw [zero_add]; exact hu.2 _ he.1 he.2)
  · exact fun h => ⟨relabel_density (disjointEquiv α β) (isDensityState_kronecker ha.1 hb.1),
      fun σ hs he => sub_eq_zero.mp (h _ ((compatible_iff f hk ha hb σ).mp ⟨hs,he⟩))⟩

end
end QatlibQuantumMeasurement.Papers.PureUDA23
