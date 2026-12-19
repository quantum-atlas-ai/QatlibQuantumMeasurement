module

public import QatlibQuantumMeasurement.Papers.PureUDA23.ProductUDA
import Mathlib.Tactic.NormNum

/-!
# Lemma 2, failure of the converse

Take two Bell states of opposite relative sign and the same pure
third qubit. Each product is two-body determined. Their one-body
marginals are identical.
-/

open Matrix Complex
namespace QatlibQuantumMeasurement.Papers.PureUDA23

private theorem full_order {I : Type*} [Fintype I] [DecidableEq I]
    {α : I → Type*} [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)]
    {A : Matrix (MultiBasis α) (MultiBasis α) ℂ} (ha : IsDensityState A) :
    IsKUDA (Fintype.card I) A := by
  refine ⟨ha,fun B _ he => ?_⟩
  specialize he Finset.univ Finset.card_univ
  ext x y
  let S := (Finset.univ : Finset I)
  let e := splitBasis α S
  have uniq (u v : (i : (Sᶜ : Finset I)) → α i) : u = v := by
    funext i
    have hi := i.property
    simp [S] at hi
  let : Unique ((i : (Sᶜ : Finset I)) → α i) := ⟨⟨(e x).2⟩,fun v => uniq v _⟩
  have hh := congrFun (congrFun he (e x).1) (e y).1
  change ∑ z, B (e.symm ((e x).1,z)) (e.symm ((e y).1,z)) =
    ∑ z, A (e.symm ((e x).1,z)) (e.symm ((e y).1,z)) at hh
  rw [Fintype.sum_unique,Fintype.sum_unique,uniq default (e x).2,
    Prod.mk.eta,Equiv.symm_apply_apply,uniq (e x).2 (e y).2,Prod.mk.eta,
    Equiv.symm_apply_apply] at hh
  exact hh

private abbrev α : Bool → Type := fun _ => Bool
private abbrev β : Unit → Type := fun _ => Bool

private noncomputable def v (s : ℂ) (x : MultiBasis α) :=
  if x = (fun _ => false) then (Real.sqrt 2 : ℂ)/2
  else if x = (fun _ => true) then s*(Real.sqrt 2 : ℂ)/2 else 0

private lemma vpure (s : ℂ) (hs : star s*s = 1) : IsPureState (ketBra (v s)) := by
  let a : MultiBasis α := fun _ => false
  let b : MultiBasis α := fun _ => true
  have hn : b ≠ a := by intro h; exact (by decide : true ≠ false) (congrFun h true)
  have hr : (Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ) = 2 := by
    rw [← ofReal_mul,Real.mul_self_sqrt (by norm_num)]
    simp
  refine ⟨v s,?_,rfl⟩
  have h (x : MultiBasis α) : star (v s x)*v s x =
      (if x = a then (1:ℂ)/2 else 0) + (if x = b then (1:ℂ)/2 else 0) := by
    by_cases hx : x = a
    · subst x
      simp [v,← show a = (fun _ => false) from rfl,
        Ne.symm hn,div_mul_div_comm,hr]
    by_cases hy : x = b
    · subst x
      simp only [v,← show a = (fun _ => false) from rfl,← show b = (fun _ => true) from rfl,
        hn,ite_false,ite_true,star_div₀,star_mul,star_def,conj_ofReal,map_ofNat,zero_add]
      rw [star_def] at hs
      calc
        _ = (starRingEnd ℂ s*s)*((Real.sqrt 2:ℂ)*(Real.sqrt 2:ℂ))/4 := by ring
        _ = _ := by rw [hs,hr];norm_num
    simp [v,← show a = (fun _ => false) from rfl,← show b = (fun _ => true) from rfl,hx,hy]
  simp_rw [h]
  rw [Finset.sum_add_distrib]
  norm_num

private def z (x : MultiBasis β) : ℂ := if x = (fun _ => false) then 1 else 0

private lemma zpure : IsPureState (ketBra z) := by
  refine ⟨z,?_,rfl⟩
  simp [z]

private lemma coincide (x y : MultiBasis α) (j : Bool) (h : x j = y j) :
    ketBra (v 1) x y = ketBra (v (-1)) x y := by
  simp only [ketBra,v]
  split_ifs <;> subst_vars <;> simp_all
  ring

/-- A three-party witness for strictness in Lemma 2. -/
public theorem two_but_not_one :
    ∃ A : Matrix (MultiBasis (sumLocalBasis (fun _ : Bool => Bool) (fun _ : Unit => Bool))) (MultiBasis (sumLocalBasis (fun _ : Bool => Bool) (fun _ : Unit => Bool))) ℂ,
      IsKUDA 2 A ∧ ¬ IsKUDA 1 A := by
  let D := fun s => disjointTensor (ketBra (v s)) (ketBra z)
  have hd (s : ℂ) (hs : star s*s = 1) : IsKUDA 2 (D s) := by
    have ha := full_order (α:=α) (isDensityState_of_isPureState (vpure s hs))
    have hb := full_order (α:=β) (isDensityState_of_isPureState zpure)
    simpa [D] using additivity_tensor_max le_rfl le_rfl ha hb (Or.inr zpure)
  refine ⟨D 1,hd 1 (by simp),fun h => ?_⟩
  have he : D (-1) = D 1 := by
    refine h.2 _ (hd (-1) (by simp)).1 fun S hS => ?_
    obtain ⟨j,hj⟩ : ∃ j, (Sum.inl j : Bool ⊕ Unit) ∉ S := by
      by_contra! hc
      have hsub : ({Sum.inl true,Sum.inl false} : Finset (Bool ⊕ Unit)) ⊆ S := by
        intro k hk
        simp only [Finset.mem_insert,Finset.mem_singleton] at hk
        rcases hk with rfl|rfl <;> exact hc _
      have hh := Finset.card_le_card hsub
      simp [hS] at hh
    ext x y
    apply Finset.sum_congr rfl
    intro u _
    simp only [Matrix.submatrix_apply,D,disjointTensor,Matrix.kroneckerMap_apply]
    rw [coincide _ _ j (by simp [disjointEquiv,splitBasis,hj]; rfl)]
  have hh := congrFun (congrFun he ((disjointEquiv α β).symm (fun _ => false,fun _ => false)))
    ((disjointEquiv α β).symm (fun _ => true,fun _ => false))
  have hn : (fun _ : Bool => true) ≠ (fun _ => false) :=
    fun h => (by decide : true ≠ false) (congrFun h true)
  norm_num [D,disjointTensor,ketBra,Matrix.kroneckerMap_apply,v,z,hn] at hh
  have hr : (Real.sqrt 2 : ℂ) ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
  grind

end QatlibQuantumMeasurement.Papers.PureUDA23
