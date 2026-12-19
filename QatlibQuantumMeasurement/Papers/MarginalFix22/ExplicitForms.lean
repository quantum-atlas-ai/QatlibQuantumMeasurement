module

public import QatlibQuantumMeasurement.Papers.MarginalFix22.Imposition
import Mathlib.Tactic.Module

/-!
# Affinity and the singleton and pair formulas

Agreement of the prescribed reductions alone would not imply that
a particular expression is the output of a sweep. We check also that
the residual linear map kills its difference from the initial state.
-/

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

variable {I J V : Type*} [AddCommGroup V] [Module ℂ V]
  (R : I → V →ₗ[ℂ] V) (σ : I → V)

/-- Proposition 4. The sweep respects affine combinations. -/
public theorem affine_sweep (is : List I) (x y : V) (t : ℂ) :
    sweep R σ is (t • x + (1-t) • y) =
      t • sweep R σ is x + (1-t) • sweep R σ is y := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [sweep,ih,impose,map_add,map_smul]
    module

private noncomputable def residual : List I → V →ₗ[ℂ] V
  | [] => LinearMap.id
  | i::is => (LinearMap.id - R i).comp (residual is)

private theorem sweep_diff (is : List I) (x y : V) :
    sweep R σ is x - sweep R σ is y = residual R is (x-y) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [sweep,sweep,residual,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,← ih]
    simp only [impose,map_sub]
    abel

private theorem kill (hc : ∀ i j x, R j (R i x) = R i (R j x))
    (is : List I) (i : I) (hi : i ∈ is) (x : V) (hx : R i x = x) :
    residual R is x = 0 := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    rw [residual,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply]
    rcases List.mem_cons.mp hi with rfl|hm
    · suffices hh : R i (residual R is x) = residual R is x by rw [hh,sub_self]
      clear ih hi
      induction is with
      | nil => exact hx
      | cons a is ih =>
        simp only [residual,LinearMap.comp_apply,LinearMap.sub_apply,LinearMap.id_apply,
          map_sub,hc a i,ih]
    · rw [ih hm,map_zero,sub_zero]

private theorem identify (is : List I) (y x : V)
    (hy : ∀ i, R i y = σ i) (hz : residual R is y = residual R is x) :
    sweep R σ is x = y := by
  have he := sweep_diff R σ is x y
  rw [map_sub,hz,sub_self,sub_eq_zero] at he
  rw [he]
  clear he hz
  induction is with
  | nil => rfl
  | cons i is ih => rw [sweep,ih,impose,hy,sub_add_cancel]

variable [Fintype I] [Nonempty I]

omit [Nonempty I] in
private theorem kills_targets (hc : ∀ i j x, R j (R i x) = R i (R j x))
    (is : List I) (hall : ∀ i, i ∈ is) (hσ : ∀ i, R i (σ i) = σ i) :
    residual R is (∑ i, σ i) = 0 := by
  rw [map_sum]
  exact Finset.sum_eq_zero fun i _ => kill R hc is i (hall i) _ (hσ i)

/-- Eq. (8), using that every distinct singleton reduces to the
maximally mixed state on the tested site. -/
public theorem all_singletons (C : V)
    (hc : ∀ i j x, R j (R i x) = R i (R j x))
    (hu : ∀ i, R i C = C) (hσ : ∀ i, R i (σ i) = σ i)
    (hd : ∀ i j, i ≠ j → R i (σ j) = C)
    (is : List I) (hall : ∀ i, i ∈ is) :
    sweep R σ is C = (∑ i, σ i) - ((Fintype.card I:ℂ)-1) • C := by
  classical
  apply identify R σ
  · intro i
    rw [map_sub,map_smul,hu,map_sum]
    have h (j : I) : R i (σ j) = C + if i = j then (σ i-C) else 0 := by
      split
      · subst j; rw [hσ]; abel
      · rw [hd i j (by assumption),add_zero]
    simp only [h,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,← Nat.cast_smul_eq_nsmul ℂ]
    module
  · obtain ⟨i⟩ := ‹Nonempty I›
    rw [map_sub,map_smul,kills_targets R σ hc is hall hσ,
      kill R hc is i (hall i) _ (hu i),smul_zero,sub_zero]

/-- Eq. (9) from the pair and singleton reduction tables (22) and
(23). Each single-party target belongs to at least one pair. -/
public theorem all_pairs [Fintype J] (C : V) (τ : J → V) (F : I → V)
    (hc : ∀ i j x, R j (R i x) = R i (R j x))
    (hu : ∀ i, R i C = C) (hσ : ∀ i, R i (σ i) = σ i)
    (ht : ∀ j, ∃ i, R i (τ j) = τ j)
    (h22 : ∀ i, R i (∑ a, σ a) = σ i + ((Fintype.card J:ℂ)-2) • F i +
      ((Fintype.card J:ℂ)*(Fintype.card J-1:ℂ)/2-1-2*(Fintype.card J-2:ℂ)) • C)
    (h23 : ∀ i, R i (∑ j, τ j) = F i + (Fintype.card J-2:ℂ) • C)
    (is : List I) (hall : ∀ i, i ∈ is) :
    sweep R σ is C = (∑ i, σ i) - (Fintype.card J-2:ℂ) • (∑ j, τ j) +
      (1+(Fintype.card J:ℂ)^2/2-3*(Fintype.card J:ℂ)/2) • C := by
  apply identify R σ
  · intro i
    rw [map_add,map_sub,map_smul,map_smul,hu,h22,h23]
    module
  · obtain ⟨i⟩ := ‹Nonempty I›
    have hz : residual R is (∑ j, τ j) = 0 := by
      rw [map_sum]
      apply Finset.sum_eq_zero
      intro j _
      obtain ⟨a,ha⟩ := ht j
      exact kill R hc is a (hall a) _ ha
    rw [map_add,map_sub,map_smul,map_smul,hz,kills_targets R σ hc is hall hσ,
      kill R hc is i (hall i) _ (hu i)]
    simp

end QatlibQuantumMeasurement.Papers.MarginalFix22
