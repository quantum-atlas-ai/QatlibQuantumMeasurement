module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.MinimalPureBases
public import Mathlib.Data.List.Basic
import Mathlib.Tactic.FieldSimp

@[expose] public section

/-!
# Recursive phase recovery, Eqs. (2)–(10)

A binary tree records the supports of the direct sums. The outgoing
overlap is linear in the input. Each non-leaf measures two interference
intensities, scaled here by two to cancel the balanced normalization.
The slope z is the phase of the bra. The recovery proof is independent
of how the unmeasured outgoing overlap is chosen.
-/

open Complex
open scoped ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.MinimalONB23

inductive Tree (ι : Type*) where
  | tip : ι → Tree ι
  | join : Tree ι → Tree ι → Tree ι

namespace Tree

variable {ι : Type*}
local notation "V" => ι → ℂ

def leaves : Tree ι → List ι
  | tip i => [i]
  | join l r => l.leaves ++ r.leaves

def merges : Tree ι → ℕ
  | tip _ => 0
  | join l r => l.merges + r.merges + 1

/-- One constant-size solve per internal node. -/
theorem solve_count (t : Tree ι) :
    t.merges + 1 = t.leaves.length ∧ 2*t.merges + 2 = 2*t.leaves.length := by
  induction t with
  | tip => simp [merges,leaves]
  | join l r hl hr =>
    simp only [merges,leaves,List.length_append]
    omega

noncomputable section

/-- The two coefficients are the measured phase and the phase on the
second summand of the outgoing bra. -/
structure Setting where
  z : ℂ
  w : ℂ

def carry (p : Setting) (x : V) : Tree ι → ℂ
  | tip i => x i
  | join l r => (l.carry p x - p.w * r.carry p x) / (Real.sqrt 2 : ℂ)

def signal (l r : Tree ι) (p : Setting) (x : V) :=
  normSq (l.carry p x + p.z * r.carry p x)

def gamma (l r : Tree ι) (p : Setting) (x : V) :=
  star (l.carry p x) * (p.z * r.carry p x)

/-- Data agree on the canonical basis and both sets of internal nodes. -/
def same (p q : Setting) (x y : V) : Tree ι → Prop
  | tip i => normSq (x i) = normSq (y i)
  | join l r => l.same p q x y ∧ r.same p q x y ∧
    l.signal r p x = l.signal r p y ∧ l.signal r q x = l.signal r q y

def regular (p q : Setting) (x : V) : Tree ι → Prop
  | tip _ => True
  | join l r => l.regular p q x ∧ r.regular p q x ∧
    (l.gamma r p x * star (l.gamma r q x)).im ≠ 0

theorem carry_scale (t : Tree ι) (p : Setting) (x y : V) (a : ℂ)
    (h : ∀ i ∈ t.leaves, y i = a*x i) : t.carry p y = a*t.carry p x := by
  induction t with
  | tip i => exact h i (by simp [leaves])
  | join l r hl hr =>
    rw [carry,carry,hl (fun i hi => h i (List.mem_append_left _ hi)),
      hr (fun i hi => h i (List.mem_append_right _ hi))]
    ring

private theorem at_merge {l r : Tree ι} {x y : V} {a b : ℂ}
    (ha : normSq a = 1) (hb : normSq b = 1)
    (hl : ∀ i ∈ l.leaves, y i = a*x i) (hr : ∀ i ∈ r.leaves, y i = b*x i)
    (p : Setting) (he : l.signal r p x = l.signal r p y) :
    (1 * l.gamma r p x).re = (star a * b * l.gamma r p x).re := by
  unfold signal at he
  rw [l.carry_scale p x y _ hl, r.carry_scale p x y _ hr,
    show p.z*(b*r.carry p x) = b*(p.z*r.carry p x) by ring] at he
  have ho : normSq (a*l.carry p x+b*(p.z*r.carry p x)) =
      normSq (l.carry p x)+normSq (p.z*r.carry p x) + 2*(star a*b*l.gamma r p x).re := by
    have h := normSq_add_phase_mul (a*l.carry p x) (b*(p.z*r.carry p x)) 1 (by simp)
    rw [one_mul,one_mul,map_mul normSq a,map_mul normSq b,ha,hb,one_mul,one_mul,star_mul] at h
    rw [h]
    unfold gamma
    congr 3
    ring
  have hh := normSq_add_phase_mul (l.carry p x) (p.z*r.carry p x) 1 (by simp)
  rw [one_mul] at hh
  rw [ho,hh] at he
  unfold gamma at *
  linarith

/-- All local phase comparisons combine into a single global phase. -/
theorem reconstruct (t : Tree ι) (p q : Setting) (x y : V)
    (hreg : t.regular p q x) (h : t.same p q x y) :
    ∃ a : ℂ, normSq a = 1 ∧ ∀ i ∈ t.leaves, y i = a*x i := by
  induction t with
  | tip i =>
    rw [same] at h
    by_cases hi : x i = 0
    · have hy : y i = 0 := by simpa [hi] using h.symm
      exact ⟨1,by simp,by simp [leaves,hi,hy]⟩
    · exact ⟨y i/x i,by rw [normSq_div,← h,div_self (normSq_pos.mpr hi).ne'],
        by simp [leaves,div_mul_cancel₀ _ hi]⟩
  | join l r hl hr =>
    rw [regular] at hreg
    rw [same] at h
    obtain ⟨a,ha,hla⟩ := hl hreg.1 h.1
    obtain ⟨b,hb,hrb⟩ := hr hreg.2.1 h.2.1
    have hh := phase_unique_of_im_ne_zero hreg.2.2
      (at_merge ha hb hla hrb p h.2.2.1) (at_merge ha hb hla hrb q h.2.2.2)
    have hstar : a*star a = 1 := by rw [star_def,mul_conj,ha,ofReal_one]
    have hab : a = b := by
      calc
        a = a*1 := (mul_one _).symm
        _ = b := by rw [hh, ← mul_assoc, hstar, one_mul]
    subst b
    refine ⟨a,ha,?_⟩
    simp only [leaves,List.mem_append]
    exact fun i hi => hi.elim (hla i) (hrb i)

end
end Tree
end QatlibQuantumMeasurement.Papers.MinimalONB23
