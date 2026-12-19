module

public import QatlibQuantumMeasurement.Papers.PureUDA23.GroupedMarginals
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Proposition 1, genuine multipartite entanglement after merging

In a finite decomposition into (subnormalized) vectors, a pure first
marginal forces every term to factor through its vector. A genuinely
entangled term in the second decomposition then gives a product of two
genuinely entangled vectors. A cut of the merged system splitting
neither vector must be constant because the two systems share a party.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.PureUDA23

variable {X Y : Type*}

private def AllDecompositions (P : (X → ℂ) → Prop) (A : Matrix X X ℂ) :=
  ∀ (n : ℕ) (v : Fin n → X → ℂ), (∀ x y, ∑ i, v i x * star (v i y) = A x y) →
    ∃ i, P (v i)

private lemma fixed_slice {n : ℕ} (v : Fin n → X → Y → ℂ)
    (p : X → ℂ) (B : Matrix Y Y ℂ)
    (h : ∀ x y z w, ∑ i, v i x y * star (v i z w) = p x * star (p z) * B y w)
    (a x : X) (b : Y) (j : Fin n) :
    p a*v j x b = p x*v j a b := by
  let d := fun i => p a*v i x b - p x*v i a b
  have he : (∑ i, (normSq (d i) : ℂ)) = 0 := by
    calc
      _ = ∑ i, ((p a * star (p a)) * (v i x b * star (v i x b)) -
          (p a * star (p x)) * (v i x b * star (v i a b)) -
          (p x * star (p a)) * (v i a b * star (v i x b)) +
          (p x * star (p x)) * (v i a b * star (v i a b))) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [← mul_conj, ← star_def]
        simp only [d,star_sub,star_mul]
        ring
      _ = 0 := by
        rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.sum_sub_distrib,
          ← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,← Finset.mul_sum,
          h,h,h,h]
        ring
  have hz : ∑ i, normSq (d i) = 0 := by exact_mod_cast he
  have h0 := (Finset.sum_eq_zero_iff_of_nonneg
    (fun i _ => normSq_nonneg (d i))).mp hz j (Finset.mem_univ j)
  exact sub_eq_zero.mp (normSq_eq_zero.mp h0)

private lemma extract_left [Fintype X] {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    {P : (X → ℂ) → Prop} {Q : (Y → ℂ) → Prop}
    (ha : AllDecompositions P A) (hb : AllDecompositions Q B) (hp : IsPureState A)
    {n : ℕ} (v : Fin n → X → Y → ℂ)
    (h : ∀ x y z w, ∑ i, v i x y * star (v i z w) = A x z * B y w) :
    ∃ i p q, P p ∧ Q q ∧ ∀ x y, v i x y = p x * q y := by
  obtain ⟨p,hp,rfl⟩ := hp
  obtain ⟨_,he⟩ := ha 1 (fun _ => p) (fun x y => by simp [ketBra])
  obtain ⟨a,hn⟩ : ∃ a, p a ≠ 0 := by
    by_contra! hc
    simp [hc] at hp
  let f := fun i y => v i a y / p a
  have hf : ∀ y w, ∑ i, f i y * star (f i w) = B y w := by
    intro y w
    simp only [f,star_div₀,div_mul_div_comm]
    rw [← Finset.sum_div,h,ketBra]
    exact mul_div_cancel_left₀ _ (mul_ne_zero hn (star_ne_zero.mpr hn))
  obtain ⟨i,hi⟩ := hb n f hf
  refine ⟨i,p,f i,he,hi,fun x y => ?_⟩
  unfold f
  rw [← mul_div_assoc,← fixed_slice v p B h a x y i,mul_div_cancel_left₀ _ hn]

private lemma extract [Fintype X] [Fintype Y] {A : Matrix X X ℂ} {B : Matrix Y Y ℂ}
    {P : (X → ℂ) → Prop} {Q : (Y → ℂ) → Prop}
    (ha : AllDecompositions P A) (hb : AllDecompositions Q B)
    (hp : IsPureState A ∨ IsPureState B)
    {n : ℕ} (v : Fin n → X → Y → ℂ)
    (h : ∀ x y z w, ∑ i, v i x y * star (v i z w) = A x z * B y w) :
    ∃ i p q, P p ∧ Q q ∧ ∀ x y, v i x y = p x * q y := by
  rcases hp with hl|hr
  · exact extract_left ha hb hl v h
  obtain ⟨i,q,p,hq,hp,he⟩ := extract_left hb ha hr (fun i y x => v i x y)
    (fun y x w z => by rw [h,mul_comm])
  exact ⟨i,p,q,hp,hq,fun x y => (he y x).trans (mul_comm _ _)⟩

@[expose] public section

universe u

variable {I J K : Type*} {α : I → Type u} {β : J → Type u}

/-- The word formed from the two sides of a cut. -/
def splice (c : I → Bool) (x y : MultiBasis α) : MultiBasis α :=
  fun i => if c i then x i else y i

/-- A nonzero vector is genuinely entangled precisely when the only
cuts with vanishing two by two flattening minors are constant. -/
def GenuineVector (g : I → K) (v : MultiBasis α → ℂ) : Prop :=
  (∃ x, v x ≠ 0) ∧ ∀ c : K → Bool,
    (∀ x y, v x * v y = v (splice (c ∘ g) x y) * v (splice (c ∘ g) y x)) →
      ∀ a b, c a = c b

/-- Absence of a decomposition into vectors each separable across
some nontrivial cut. Weights are absorbed into the vectors. -/
def Genuine (g : I → K) (A : Matrix (MultiBasis α) (MultiBasis α) ℂ) : Prop :=
  ∀ (n : ℕ) (v : Fin n → MultiBasis α → ℂ),
    (∀ x y, ∑ i, v i x * star (v i y) = A x y) → ∃ i, GenuineVector g (v i)

end

universe u

variable {I J K : Type*} {α : I → Type u} {β : J → Type u}

private theorem splice_pair (c : I ⊕ J → Bool) (x z : MultiBasis α) (y w : MultiBasis β) :
    splice c ((disjointEquiv α β).symm (x,y)) ((disjointEquiv α β).symm (z,w)) =
    (disjointEquiv α β).symm (splice (c ∘ Sum.inl) x z,splice (c ∘ Sum.inr) y w) := by
  funext i
  cases i <;> rfl

private theorem splice_self (c : I → Bool) (x : MultiBasis α) : splice c x x = x := by
  funext i
  simp [splice]

private theorem product_vector (f : I ⊕ J → K) (hf : Function.Surjective f)
    (ho : ∃ i j, f (.inl i) = f (.inr j))
    (v : MultiBasis (sumLocalBasis α β) → ℂ)
    {p : MultiBasis α → ℂ} {q : MultiBasis β → ℂ}
    (hp : GenuineVector id p) (hq : GenuineVector id q)
    (he : ∀ x y, v ((disjointEquiv α β).symm (x,y)) = p x * q y) :
    GenuineVector f v := by
  obtain ⟨a,ha⟩ := hp.1
  obtain ⟨b,hb⟩ := hq.1
  refine ⟨⟨(disjointEquiv α β).symm (a,b),by rw [he]; exact mul_ne_zero ha hb⟩,?_⟩
  intro c hc
  have hl := hp.2 (c ∘ f ∘ Sum.inl) (by
    intro x z
    have h := hc ((disjointEquiv α β).symm (x,b)) ((disjointEquiv α β).symm (z,b))
    rw [splice_pair,splice_pair,splice_self,he,he,he,he,mul_mul_mul_comm,
      mul_mul_mul_comm _ (q b) _ (q b)] at h
    exact mul_right_cancel₀ (mul_ne_zero hb hb) h)
  have hr := hq.2 (c ∘ f ∘ Sum.inr) (by
    intro y w
    have h := hc ((disjointEquiv α β).symm (a,y)) ((disjointEquiv α β).symm (a,w))
    rw [splice_pair,splice_pair,splice_self,he,he,he,he,mul_mul_mul_comm,
      mul_mul_mul_comm (p a) _ (p a)] at h
    exact mul_left_cancel₀ (mul_ne_zero ha ha) h)
  obtain ⟨i,j,hij⟩ := ho
  have hconst : ∀ t, c t = c (f (.inl i)) := by
    intro t
    obtain ⟨x,rfl⟩ := hf t
    cases x with
    | inl x => exact hl x i
    | inr y => rw [hij]; exact hr y j
  exact fun x y => (hconst x).trans (hconst y).symm

variable [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [Fintype K] [DecidableEq K]
  [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
  [∀ j, Fintype (β j)] [∀ j, DecidableEq (β j)]

/-- Proposition 1. A surjective party labelling with at least one
shared label covers both K and Kc products. -/
public theorem genuine_grouped {k : ℕ} (f : I ⊕ J → K) (hf : Function.Surjective f)
    (ho : ∃ i j, f (.inl i) = f (.inr j)) (hk : k ≤ Fintype.card K)
    {A : Matrix (MultiBasis α) (MultiBasis α) ℂ}
    {B : Matrix (MultiBasis β) (MultiBasis β) ℂ}
    (ha : IsKUDA k A) (hb : IsKUDA k B) (ga : Genuine id A) (gb : Genuine id B)
    (hp : IsPureState A ∨ IsPureState B) :
    Genuine f (disjointTensor A B) ∧ GroupedUDA f k (disjointTensor A B) := by
  refine ⟨?_,additivity_grouped f hk ha hb hp⟩
  intro n v h
  let t := fun (i : Fin n) x y => v i ((disjointEquiv α β).symm (x,y))
  have ht : ∀ x y z w, ∑ i, t i x y * star (t i z w) = A x z * B y w := by
    intro x y z w
    unfold t
    rw [h]
    simp [disjointTensor,Matrix.kroneckerMap_apply]
  obtain ⟨i,p,q,hp,hq,he⟩ := extract (P:=GenuineVector id) (Q:=GenuineVector id) ga gb hp t ht
  exact ⟨i, product_vector f hf ho (v i) hp hq he⟩

end QatlibQuantumMeasurement.Papers.PureUDA23
