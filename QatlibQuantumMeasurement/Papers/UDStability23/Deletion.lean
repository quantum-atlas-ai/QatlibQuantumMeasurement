module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.SDiff

/-!
# Algorithm 1

The deletion count is independent of how the loss is evaluated.
The local optimality argument requires a correct decision on each
tested subset. The order of trials can be arbitrary.
-/

open Finset
namespace QatlibQuantumMeasurement.Papers.UDStability23
variable {ι : Type*} [DecidableEq ι]

/-- A completed execution from the current set A and frozen subset F
with the stated accept/reject outcomes and number of trials. -/
public inductive Run (test : Finset ι → Prop) :
    Finset ι → Finset ι → Finset ι → ℕ → Prop where
  | stop (A) : Run test A A A 0
  | drop {A F B k x} : x ∈ A → x ∉ F → test (A.erase x) →
      Run test (A.erase x) F B k → Run test A F B (k+1)
  | keep {A F B k x} : x ∈ A → x ∉ F → ¬test (A.erase x) →
      Run test A (insert x F) B k → Run test A F B (k+1)

/-- Every nonterminal choice in line 11 strictly decreases the loop
measure for either possible outcome of the numerical test. -/
public theorem step_count (A F : Finset ι) (x : ι) (hx : x ∈ A) (hf : x ∉ F)
    (h : F ⊆ A) :
    (A.erase x).card - F.card < A.card - F.card ∧
    A.card - (insert x F).card < A.card - F.card := by
  have hn := card_le_card (show insert x F ⊆ A from insert_subset_iff.mpr ⟨hx,h⟩)
  rw [card_insert_of_notMem hf] at hn ⊢
  have he := card_erase_add_one hx
  omega

private theorem result {A F B : Finset ι} {k : ℕ} {test : Finset ι → Prop}
    (h : Run test A F B k) (id : ι) (mono : Monotone test)
    (ha : test A) (hs : F ⊆ A)
    (frozen : ∀ y ∈ F, y ≠ id → ¬test (A.erase y)) :
    k+F.card=A.card ∧ F ⊆ B ∧ B ⊆ A ∧ test B ∧
    ∀ x ∈ B, x ≠ id → ¬test (B.erase x) := by
  induction h with
  | stop => exact ⟨Nat.zero_add _,Subset.rfl,Subset.rfl,ha,frozen⟩
  | @drop A F B k x hx hf he _ ih =>
    have hsub : F ⊆ A.erase x := fun y hy =>
      mem_erase.mpr ⟨fun e => hf (e ▸ hy),hs hy⟩
    obtain ⟨hc,hm,hb,ht,hq⟩ := ih he hsub (fun y hy hne hh =>
      frozen y hy hne (mono (erase_subset_erase y (erase_subset _ _)) hh))
    exact ⟨by have := card_erase_add_one hx;omega,hm,hb.trans (erase_subset _ _),ht,hq⟩
  | @keep A F B k x hx hf he _ ih =>
    obtain ⟨hc,hm,hb,ht,hq⟩ := ih ha (insert_subset_iff.mpr ⟨hx,hs⟩) (by
      intro y hy hne
      rcases mem_insert.mp hy with rfl|h
      · exact he
      · exact frozen y h hne)
    rw [card_insert_of_notMem hf] at hc
    exact ⟨by omega,(subset_insert _ _).trans hm,hb,ht,hq⟩

/-- Starting at F={I}, one pass suffices for inclusion-minimality
among subsets retaining the identity, with an exact monotone test. -/
public theorem local_optimality {A B : Finset ι} {k : ℕ} {test : Finset ι → Prop}
    (id : ι) (hi : id ∈ A) (ha : test A) (mono : Monotone test)
    (h : Run test A {id} B k) :
    k < A.card ∧ id ∈ B ∧ B ⊆ A ∧ test B ∧
    ∀ C ⊆ B, id ∈ C → test C → C = B := by
  obtain ⟨hc,hm,hb,ht,hq⟩ := result h id mono ha (by simpa using hi) (by simp)
  rw [card_singleton] at hc
  refine ⟨by omega,hm (mem_singleton_self _),hb,ht,fun C hs hd hu => Subset.antisymm hs ?_⟩
  intro x hx
  by_contra hn
  exact hq x hx (fun e => hn (e ▸ hd)) (mono (show C ⊆ B.erase x from fun y hy =>
    mem_erase.mpr ⟨fun e => hn (e ▸ hy),hs hy⟩) hu)

end QatlibQuantumMeasurement.Papers.UDStability23
