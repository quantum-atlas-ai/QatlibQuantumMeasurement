module

public import QatlibQuantumMeasurement.Papers.RuleOfThree20.RuleOfThreeRisk
import Mathlib.Data.Finset.Lattice.Fold

/-!
# The symmetric higher-outcome model

A record's maximum likelihood depends only on its largest multiplicity.
Summing by the coincidence patterns of the first three entries avoids
any assumption about how a tie is broken.
-/

open Finset

namespace QatlibQuantumMeasurement.Papers.RuleOfThree20

noncomputable section

variable {ι : Type*} [DecidableEq ι]
private def mass (p q : ℝ) (n k : ℕ) := p^k * q^(n-k)

/-- Likelihood of the observed word under hypothesis i in (27). -/
@[expose] public def likelihood (p q : ℝ) (x : List ι) (i : ι) :=
  p^(x.count i) * q^(x.length-x.count i)

private lemma more {p q : ℝ} (hp : q < p) (hq : 0 < q)
    {k l n : ℕ} (h : k < l) (hl : l ≤ n) : mass p q n k < mass p q n l := by
  have hp' := hq.trans hp
  have he : n-k=(l-k)+(n-l) := by omega
  unfold mass
  rw [he,pow_add,← mul_assoc,show p^l = p^k*p^(l-k) by rw [← pow_add,Nat.add_sub_of_le h.le]]
  exact mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hp hq.le (by omega : l-k ≠ 0)) (by positivity)) (by positivity)

/-- Proposition 2. The ambiguity relation is equality of multiplicities. -/
public theorem ambiguous {p q : ℝ} (hp : q < p) (hq : 0 < q)
    (x : List ι) (i j : ι) : likelihood p q x i = likelihood p q x j ↔ x.count i = x.count j := by
  change mass p q x.length (x.count i) = mass p q x.length (x.count j) ↔ _
  constructor
  · intro h
    rcases lt_trichotomy (x.count i) (x.count j) with hlt|he|hgt
    · exact ((more hp hq hlt (List.count_le_length ..)).ne h).elim
    · exact he
    · exact ((more hp hq hgt (List.count_le_length ..)).ne h.symm).elim
  · intro h;rw [h]

variable [Fintype ι] [Nonempty ι]

/-- The per-record contribution to equal-prior success before division by N. -/
@[expose] public def peak (p q : ℝ) (x : List ι) :=
  univ.sup' univ_nonempty (likelihood p q x)

private lemma plurality {p q : ℝ} (hp : q < p) (hq : 0 < q)
    (x : List ι) (y : ι) (k : ℕ) (hy : x.count y = k) (h : ∀ i, x.count i ≤ k) :
    peak p q x = mass p q x.length k := by
  subst k
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun i _ => ?_
    rcases (h i).eq_or_lt with h'|h'
    · exact (ambiguous hp hq _ i y).mpr h' |>.le
    · exact (more hp hq h' (List.count_le_length ..)).le
  · exact Finset.le_sup' (likelihood p q x) (mem_univ y)

private def multiplicity₃ (a b c : ι) :=
  if b=a then (if c=a then 3 else 2) else if c ∈ ({a,b} : Finset ι) then 2 else 1

private def multiplicity₄ (a b c d : ι) :=
  if b=a then (if c=a then (if d=a then 4 else 3) else if d=a then 3 else 2)
  else if c=a then (if d=a then 3 else 2)
  else if c=b then (if d=b then 3 else 2)
  else if d ∈ ({a,b,c} : Finset ι) then 2 else 1

private lemma peak₂ {p q : ℝ} (hp : q < p) (hq : 0 < q) (a b : ι) :
    peak p q [a,b] = mass p q 2 (if b=a then 2 else 1) := by
  apply plurality hp hq _ a
  · simp [List.count_cons];grind
  · intro i;simp [List.count_cons];grind

private lemma peak₃ {p q : ℝ} (hp : q < p) (hq : 0 < q) (a b c : ι) :
    peak p q [a,b,c] = mass p q 3 (multiplicity₃ a b c) := by
  apply plurality hp hq _ (if b=c then b else a)
  · simp [multiplicity₃,List.count_cons];grind
  · intro i;simp [multiplicity₃,List.count_cons];grind

set_option maxHeartbeats 550000 in
private lemma peak₄ {p q : ℝ} (hp : q < p) (hq : 0 < q) (a b c d : ι) :
    peak p q [a,b,c,d] = mass p q 4 (multiplicity₄ a b c d) := by
  let y := if b=c ∨ b=d then b else if c=d then c else a
  apply plurality hp hq _ y
  · simp [y,multiplicity₄,List.count_cons];grind
  · intro i;simp [multiplicity₄,List.count_cons];grind

omit [Nonempty ι] in
private lemma weighted (s : Finset ι) (x y : ℝ) :
    (∑ d, if d ∈ s then x else y) = s.card*x + ((Fintype.card ι:ℝ)-s.card)*y := by
  have h (d : ι) : (if d ∈ s then x else y) = (if d ∈ s then x-y else 0) + y := by
    split <;> ring
  simp_rw [h]
  rw [sum_add_distrib,← sum_filter]
  simp
  ring

omit [Nonempty ι] in
private lemma single_sum (a : ι) (x y : ℝ) :
    (∑ d, if d=a then x else y) = x + ((Fintype.card ι:ℝ)-1)*y := by
  simpa using weighted {a} x y

private lemma sum₃ {p q : ℝ} (hp : q < p) (hq : 0 < q) (a b : ι) :
    (∑ c, peak p q [a,b,c]) =
    if b=a then p^3 + ((Fintype.card ι:ℝ)-1)*(p^2*q)
    else 2*(p^2*q) + ((Fintype.card ι:ℝ)-2)*(p*q^2) := by
  simp_rw [peak₃ hp hq]
  by_cases h : b=a
  · subst b
    simp only [multiplicity₃,ite_true,apply_ite (mass p q 3)]
    rw [single_sum]
    norm_num [mass]
  · simp only [multiplicity₃,ite_eq_right h,apply_ite (mass p q 3)]
    rw [weighted]
    norm_num [mass,Ne.symm h]

private lemma sum₄ {p q : ℝ} (hp : q < p) (hq : 0 < q) (a b c : ι) :
    let N : ℝ := Fintype.card ι
    let t := p^3*q + (N-1)*(p^2*q^2)
    (∑ d, peak p q [a,b,c,d]) =
    if b=a then (if c=a then p^4 + (N-1)*(p^3*q) else t)
    else if c ∈ ({a,b} : Finset ι) then t else 3*(p^2*q^2) + (N-3)*(p*q^3) := by
  intro N t
  simp_rw [peak₄ hp hq]
  by_cases h : b=a
  · subst b
    by_cases hc : c=a <;>
      simp only [multiplicity₄,hc,ite_true,ite_false,apply_ite (mass p q 4)] <;>
      rw [single_sum] <;> norm_num [mass,t,N]
  · by_cases hc : c=a
    · subst c
      simp only [multiplicity₄,ite_eq_right h,ite_true,mem_insert_self,apply_ite (mass p q 4)]
      rw [single_sum]
      norm_num [mass,t,N]
    by_cases hb : c=b
    · subst c
      simp only [multiplicity₄,ite_eq_right h,ite_true,apply_ite (mass p q 4)]
      rw [single_sum]
      norm_num [mass,t,N]
    · simp only [multiplicity₄,ite_eq_right h,ite_eq_right hc,ite_eq_right hb,
        apply_ite (mass p q 4)]
      rw [weighted]
      norm_num [mass,N,Ne.symm h,Ne.symm hc,Ne.symm hb,hc,hb]

/-- Propositions 3 and 4, including the expression for the fourth
measurement. The normalization is the equal prior. -/
public theorem higher_success {N : ℕ} [NeZero N] (p : ℝ) (hn : 2 < N)
    (hp : 1/(N:ℝ) < p) (hu : p < 1) :
    let n : ℝ := N
    let q := (1-p)/(n-1)
    let S₂ := (∑ a : Fin N, ∑ b, peak p q [a,b])/n
    let S₃ := (∑ a : Fin N, ∑ b, ∑ c, peak p q [a,b,c])/n
    let S₄ := (∑ a : Fin N, ∑ b, ∑ c, ∑ d, peak p q [a,b,c,d])/n
    S₂ = p ∧
    S₃ = p/(n-1) * ((n-2)+(n+1)*p-n*p^2) ∧
    S₄ = p/(n-1)^2 * ((n-2)*(n-3)+3*(n^2-3)*p+(4+7*n-5*n^2)*p^2+2*n*(n-2)*p^3) ∧
    p < S₃ ∧ S₃ < S₄ := by
  intro n q S₂ S₃ S₄
  have h2 : 2<n := by unfold n;exact_mod_cast hn
  have h0 : 0<n := by linarith
  have h1 : 0<n-1 := by linarith
  have hpos : 0<p := (div_pos one_pos h0).trans hp
  have hgap : 0<n*p-1 := by linarith [(div_lt_iff₀ h0).mp hp]
  have hq : 0<q := div_pos (sub_pos.mpr hu) h1
  have hqp : q<p := (div_lt_iff₀ h1).mpr (by linarith)
  have hs₂ : S₂ = p := by
    unfold S₂
    simp only [peak₂ hqp hq,apply_ite (mass p q 2),single_sum,Fintype.card_fin,
      sum_const,card_univ,nsmul_eq_mul]
    change (n * (mass p q 2 2 + (n-1)*mass p q 2 1))/n = p
    norm_num [mass,q]
    field_simp
    ring
  let z := p/(n-1) * ((n-2)+(n+1)*p-n*p^2)
  let w := p/(n-1)^2 * ((n-2)*(n-3)+3*(n^2-3)*p+(4+7*n-5*n^2)*p^2+2*n*(n-2)*p^3)
  have hs₃ : S₃ = z := by
    unfold S₃
    simp only [sum₃ hqp hq,single_sum,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul]
    unfold z q;unfold n at h0 h1 ⊢
    field_simp
    ring
  have hs₄ : S₄ = w := by
    have hr (a b : Fin N) : (∑ c, ∑ d, peak p q [a,b,c,d]) =
        let t := p^3*q + (n-1)*(p^2*q^2)
        if b=a then p^4 + (n-1)*(p^3*q) + (n-1)*t
        else 2*t+(n-2)*(3*(p^2*q^2) + (n-3)*(p*q^3)) := by
      simp_rw [sum₄ hqp hq]
      by_cases h : b=a
      · simp only [h,ite_true,single_sum,Fintype.card_fin,n]
      · simp only [ite_eq_right h]
        rw [weighted]
        norm_num [Ne.symm h,n]
    unfold S₄
    simp only [hr,single_sum,Fintype.card_fin,sum_const,card_univ,nsmul_eq_mul]
    unfold w q;unfold n at h0 h1 ⊢
    field_simp
    ring
  rw [hs₂,hs₃,hs₄]
  have hd : z-p = p*(1-p)*(n*p-1)/(n-1) := by unfold z;field_simp;ring
  have he : w-z = 2*p*(1-p)^2*(n-2)*(n*p-1)/(n-1)^2 := by unfold w z;field_simp;ring
  have h3 : 0 < 1-p := sub_pos.mpr hu
  have h4 : 0 < n-2 := by linarith
  exact ⟨rfl,rfl,rfl,sub_pos.mp (hd.symm ▸ (by positivity : 0 < p*(1-p)*(n*p-1)/(n-1))),
    sub_pos.mp (he.symm ▸ (by positivity : 0 < 2*p*(1-p)^2*(n-2)*(n*p-1)/(n-1)^2))⟩

/-- Any array of words, including the complete arrays at depths two
through four. Maximum likelihood attains the optimum over all Markov
post-processings, including arbitrary randomization at ties. -/
public theorem peak_optimal {Ω : Type*} [Fintype Ω] (p q : ℝ) (word : Ω → List ι) :
    IsGreatest {s | ∃ W : Ω → ι → ℝ,
      (∀ x i, 0 ≤ W x i) ∧ (∀ x, ∑ i, W x i = 1) ∧
      (∑ x, ∑ i, W x i * likelihood p q (word x) i)/(Fintype.card ι:ℝ) = s}
      ((∑ x, peak p q (word x))/(Fintype.card ι:ℝ)) := by
  constructor
  · have h (x : Ω) := exists_mem_eq_sup' univ_nonempty (likelihood p q (word x))
    choose y _ hy using h
    refine ⟨fun x i => if i = y x then 1 else 0,
      fun _ _ => by dsimp;split <;> norm_num,fun _ => by simp,?_⟩
    simp [peak,hy]
  · rintro _ ⟨W,hp,hs,rfl⟩
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine sum_le_sum fun x _ => ?_
    calc
      _ ≤ ∑ i, W x i * peak p q (word x) := sum_le_sum fun i _ =>
        mul_le_mul_of_nonneg_left (le_sup' _ (mem_univ i)) (hp x i)
      _ = _ := by rw [← sum_mul,hs,one_mul]

end
end QatlibQuantumMeasurement.Papers.RuleOfThree20
