module

public import QatlibQuantumMeasurement.Papers.MarginalFix22.ExplicitForms
public import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Module

/-!
# Pair incidence in Supplemental Material B

We count unordered pairs as two-element subsets. Each singleton
appears in exactly n−1 pairs. This accounts for the multiplicities
in the reductions (22) and (23).
-/

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

variable {V J : Type*} [AddCommGroup V] [Module ℂ V] [Fintype J] [DecidableEq J]

public abbrev Pairs (J : Type*) [Fintype J] := ↥((Finset.univ : Finset J).powersetCard 2)

omit [DecidableEq J] in
private lemma size (e : Pairs J) : e.val.card = 2 :=
  (Finset.mem_powersetCard.mp e.property).2

private lemma degree (j : J) :
    (Finset.univ.filter (fun e : Pairs J => j ∈ e.val)).card = Fintype.card J - 1 := by
  rw [← Finset.card_univ,← Finset.card_erase_of_mem (Finset.mem_univ j)]
  symm
  refine Finset.card_bij (fun k h => ⟨{j,k},Finset.mem_powersetCard.mpr
    ⟨Finset.subset_univ _,Finset.card_pair (Ne.symm (Finset.mem_erase.mp h).1)⟩⟩) ?_ ?_ ?_
  · intros; simp
  · intro a ha b hb h
    have he : ({j,a} : Finset J) = {j,b} := congrArg Subtype.val h
    have hn := (Finset.mem_erase.mp ha).1
    have hm : a ∈ ({j,b} : Finset J) := he ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simpa [hn] using hm
  · intro e he
    have hm := (Finset.mem_filter.mp he).2
    obtain ⟨x,y,hxy,h⟩ := Finset.card_eq_two.mp (size e)
    rw [h] at hm
    simp only [Finset.mem_insert,Finset.mem_singleton] at hm
    rcases hm with rfl|rfl
    · exact ⟨y,by simp [Ne.symm hxy],Subtype.ext h.symm⟩
    · exact ⟨x,by simp [hxy],Subtype.ext (by simpa [Finset.pair_comm] using h.symm)⟩

private lemma double_sum [Nonempty J] (f : J → V) :
    (∑ e : Pairs J, ∑ j ∈ e.val, f j) = (Fintype.card J-1:ℂ) • ∑ j, f j := by
  have hs (e : Pairs J) : ∑ j ∈ e.val, f j = ∑ j, if j ∈ e.val then f j else 0 := by
    rw [← Finset.sum_filter]
    simp
  simp_rw [hs]
  rw [Finset.sum_comm,Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_filter,Finset.sum_const,degree,← Nat.cast_smul_eq_nsmul ℂ,
    Nat.cast_sub (Fintype.card_pos (α:=J)),Nat.cast_one]

private lemma pair_card [Nonempty J] :
    (Fintype.card (Pairs J):ℂ) = (Fintype.card J:ℂ)*(Fintype.card J-1:ℂ)/2 := by
  have h := double_sum (fun _ : J => (1:ℂ))
  simp only [Finset.sum_const,size,Finset.card_univ,nsmul_eq_mul,smul_eq_mul,
    Nat.cast_ofNat,mul_one] at h
  rw [eq_div_iff (by norm_num : (2:ℂ) ≠ 0),h,mul_comm]

private lemma sum_incident (e : Pairs J) (τ : J → V) (C : V) :
    (∑ j, if j ∈ e.val then τ j-C else 0) = (∑ j ∈ e.val, τ j) - (2:ℂ) • C := by
  rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,
    Finset.sum_sub_distrib,Finset.sum_const,size,← Nat.cast_smul_eq_nsmul ℂ,Nat.cast_ofNat]

/-- Pair and singleton formulas from the local overlap rule alone.
An off-diagonal pair intersection contains at most one site. -/
public theorem pair_reconstruction [Nonempty J] [Nonempty (Pairs J)]
    (R : Pairs J → V →ₗ[ℂ] V) (σ : Pairs J → V) (τ : J → V) (C : V)
    (hc : ∀ i j x, R j (R i x) = R i (R j x))
    (hu : ∀ i, R i C = C) (hσ : ∀ i, R i (σ i) = σ i)
    (hτ : ∀ e j, R e (τ j) = if j ∈ e.val then τ j else C)
    (hov : ∀ e f, e ≠ f → R e (σ f) =
      C + ∑ j ∈ f.val, if j ∈ e.val then τ j - C else 0)
    (is : List (Pairs J)) (hall : ∀ i, i ∈ is) :
    sweep R σ is C = (∑ i, σ i) - (Fintype.card J-2:ℂ) • (∑ j, τ j) +
      (1+(Fintype.card J:ℂ)^2/2-3*(Fintype.card J:ℂ)/2) • C := by
  let F := fun e : Pairs J => ∑ j ∈ e.val, τ j
  refine all_pairs R σ C τ F hc hu hσ ?_ ?_ ?_ is hall
  · intro j
    obtain ⟨e⟩ := ‹Nonempty (Pairs J)›
    obtain ⟨x,y,hxy,_⟩ := Finset.card_eq_two.mp (size e)
    obtain ⟨k,hk⟩ : ∃ k, j ≠ k :=
      if hj : j = x then ⟨y,hj.symm ▸ hxy⟩ else ⟨x,hj⟩
    refine ⟨⟨{j,k},Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,Finset.card_pair hk⟩⟩,?_⟩
    simp [hτ]
  · intro e
    let f := fun j => if j ∈ e.val then τ j-C else 0
    have hg (a : Pairs J) : R e (σ a) = C + (∑ j ∈ a.val, f j) +
        if e = a then σ e - C - (∑ j ∈ e.val, f j) else 0 := by
      split
      · subst a; rw [hσ]; abel
      · rw [hov e a (by assumption),add_zero]
    have hsum : ∑ j ∈ e.val, f j = F e - (2:ℂ) • C := by
      simpa only [F,f,Finset.inter_self,← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter]
        using sum_incident e τ C
    rw [map_sum]
    simp only [hg,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,← Nat.cast_smul_eq_nsmul ℂ,pair_card,double_sum,hsum]
    have htot : ∑ j, f j = F e - (2:ℂ) • C := sum_incident e τ C
    rw [htot]
    module
  · intro e
    have hd (j : J) : R e (τ j) = C + if j ∈ e.val then τ j-C else 0 := by
      rw [hτ]; split <;> abel
    rw [map_sum]
    simp only [hd,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
      ← Nat.cast_smul_eq_nsmul ℂ,sum_incident]
    unfold F
    module

end QatlibQuantumMeasurement.Papers.MarginalFix22
