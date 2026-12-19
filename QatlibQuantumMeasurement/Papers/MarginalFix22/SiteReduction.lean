module

public import QatlibQuantumMeasurement.Papers.MarginalFix22.Feasibility
import Mathlib.Data.Fintype.Prod

/-!
# Concrete reductions on arbitrary finite multipartite systems

The coordinate chart e identifies the global basis with the product
of the site bases, possibly of different dimensions. Erasing one
site takes the partial trace and restores a normalized identity at
that site. Successive erasures implement the full complement trace.
-/

open Matrix Complex Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

noncomputable section

variable {d : ℕ} {I : Type*} [DecidableEq I] {A : I → Type*}
  (e : Fin d ≃ (∀ i, A i))
local notation "M" => Operator d

@[expose] public def put (i : I) (a : A i) (x : Fin d) : Fin d :=
  e.symm (Function.update (e x) i a)

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]

@[expose] public def eraseAt (i : I) : M →ₗ[ℂ] M where
  toFun X := Matrix.of fun x y => if e x i = e y i then
    (Fintype.card (A i):ℂ)⁻¹ * ∑ a, X (put e i a x) (put e i a y) else 0
  map_add' X Y := by
    ext x y
    simp only [Matrix.of_apply,Matrix.add_apply]
    split <;> simp [Finset.sum_add_distrib,mul_add]
  map_smul' c X := by
    ext x y
    simp only [Matrix.of_apply,RingHom.id_apply,Matrix.smul_apply,smul_eq_mul]
    split <;> simp [Finset.mul_sum,mul_left_comm]

private lemma entry (i : I) (X : M) (x y : Fin d) :
    eraseAt e i X x y = if e x i = e y i then
      (Fintype.card (A i):ℂ)⁻¹ * ∑ a, X (put e i a x) (put e i a y) else 0 := rfl

private lemma flip (i : I) (X : M) (hx : X.IsHermitian) : (eraseAt e i X).IsHermitian := by
  ext x y
  change star (eraseAt e i X y x) = eraseAt e i X x y
  simp only [entry, @eq_comm _ (e y i) (e x i)]
  split
  · simp only [star_mul,star_sum,star_inv₀,star_natCast,hx.apply]
    rw [mul_comm]
  · simp

private lemma swap_sites (i j : I) (X : M) :
    eraseAt e i (eraseAt e j X) = eraseAt e j (eraseAt e i X) := by
  by_cases hij : i = j
  · subst j; rfl
  ext x y
  simp only [entry,put,Equiv.apply_symm_apply,Function.update_of_ne hij,
    Function.update_of_ne (Ne.symm hij),Function.update_comm hij]
  by_cases hi : e x i = e y i <;> by_cases hj : e x j = e y j <;>
    simp [hi,hj,← Finset.mul_sum]
  rw [Finset.sum_comm,mul_left_comm]

private def exchange (i : I) (t : Fin d × Fin d × A i) :=
  if e t.1 i = e t.2.1 i then
    (put e i t.2.2 t.1,put e i t.2.2 t.2.1,e t.1 i) else t

private lemma self_adjoint (i : I) (X Y : M) :
    (eraseAt e i X * Y).trace = (X * eraseAt e i Y).trace := by
  let u : Equiv.Perm (Fin d × Fin d × A i) := Function.Involutive.toPerm (exchange e i) (by
    rintro ⟨x,y,a⟩
    by_cases h : e x i = e y i
    · simp [exchange,put,← h]
      simp [h]
    · simp [exchange,h])
  have hu : ∀ t, u t = exchange e i t := fun _ => rfl
  let F := fun t : Fin d × Fin d × A i =>
    if e t.1 i = e t.2.1 i then X t.1 t.2.1 *
      Y (put e i t.2.2 t.2.1) (put e i t.2.2 t.1) else 0
  let c := (Fintype.card (A i):ℂ)⁻¹
  calc
    _ = c * ∑ t, F (u t) := by
      simp only [trace,diag_apply,mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [entry]
      by_cases h : e x i = e y i
      · simp [c,F,hu,exchange,put,← h,Finset.mul_sum,Finset.sum_mul,mul_assoc]
        simp [h]
      · simp [F,hu,exchange,h]
    _ = c * ∑ t, F t := by rw [Equiv.sum_comp u F]
    _ = _ := by
      simp only [trace,diag_apply,mul_apply,Fintype.sum_prod_type,Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
      rw [entry]
      by_cases h : e x i = e y i
      · simp [c,F,h,Finset.mul_sum,mul_left_comm]
      · simp [F,h,Ne.symm h]

variable [∀ i, Nonempty (A i)]

private lemma unital (i : I) : eraseAt e i 1 = 1 := by
  have hn : (Fintype.card (A i):ℂ) ≠ 0 := by positivity
  ext x y
  rw [entry]
  by_cases h : x = y
  · subst y; simp [hn]
  by_cases hi : e x i = e y i
  · have hd (a : A i) : put e i a x ≠ put e i a y := by
      intro he
      apply h
      apply e.injective
      funext j
      by_cases hj : j = i
      · subst j; exact hi
      simpa [put,hj] using congrArg (fun z => e z j) he
    simp [hi,h,one_apply,hd]
  · simp [hi,h,one_apply]

private lemma twice (i : I) (X : M) : eraseAt e i (eraseAt e i X) = eraseAt e i X := by
  have hn : (Fintype.card (A i):ℂ) ≠ 0 := by positivity
  ext x y
  simp only [entry,put,Equiv.apply_symm_apply,Function.update_self,Function.update_idem,
    ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
  rw [mul_inv_cancel_left₀ hn]


@[expose] public def eraseSites : List I → M →ₗ[ℂ] M
  | [] => LinearMap.id
  | i::is => (eraseAt e i).comp (eraseSites is)

omit [∀ i, Nonempty (A i)] in
private lemma pass (is : List I) (i : I) (X : M) :
    eraseSites e is (eraseAt e i X) = eraseAt e i (eraseSites e is X) := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    simp only [eraseSites,LinearMap.comp_apply,ih]
    exact swap_sites e j i _

omit [∀ i, Nonempty (A i)] in
private lemma commute (is js : List I) (X : M) :
    eraseSites e is (eraseSites e js X) = eraseSites e js (eraseSites e is X) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [eraseSites,LinearMap.comp_apply,pass,ih]

private lemma erased (is : List I) (i : I) (hi : i ∈ is) (X : M) :
    eraseAt e i (eraseSites e is X) = eraseSites e is X := by
  induction is with
  | nil => contradiction
  | cons j is ih =>
    simp only [eraseSites,LinearMap.comp_apply]
    rcases List.mem_cons.mp hi with rfl|hm
    · exact twice e i _
    · rw [swap_sites,ih hm]

private lemma idem (is : List I) (X : M) :
    eraseSites e is (eraseSites e is X) = eraseSites e is X := by
  induction is with
  | nil => rfl
  | cons j is ih =>
    simp only [eraseSites,LinearMap.comp_apply,pass,ih,twice]

omit [∀ i, Nonempty (A i)] in
private lemma hs_pair (is : List I) (X Y : M) :
    (eraseSites e is X * Y).trace = (X * eraseSites e is Y).trace := by
  induction is generalizing Y with
  | nil => rfl
  | cons i is ih =>
    simp only [eraseSites,LinearMap.comp_apply,self_adjoint,ih,pass]

private lemma maps_one (is : List I) : eraseSites e is 1 = 1 := by
  induction is with
  | nil => rfl
  | cons i is ih => simp only [eraseSites,LinearMap.comp_apply,ih,unital]

private lemma preserves_trace (is : List I) (X : M) : (eraseSites e is X).trace = X.trace := by
  simpa [maps_one] using hs_pair e is X 1

omit [∀ i, Nonempty (A i)] in
private lemma preserves_hermitian (is : List I) (X : M) (hx : X.IsHermitian) :
    (eraseSites e is X).IsHermitian := by
  induction is with
  | nil => exact hx
  | cons i is ih => exact flip e i _ ih

variable [Fintype I]

/-- The marginal on S, extended back by the maximally mixed operator
on its complement. -/
@[expose] public def reduction (S : Finset I) : M →ₗ[ℂ] M :=
  eraseSites e (Sᶜ : Finset I).toList

/-- All projection identities used by Propositions 1–10, for arbitrary
subsets of sites, given density targets on the indicated supports
with the prescribed overlap agreement. -/
public theorem reduction_laws {ι : Type*} (S : ι → Finset I) (σ : ι → M)
    (hd : ∀ i, IsDensityOperator (σ i))
    (hf : ∀ i, reduction e (S i) (σ i) = σ i)
    (ha : ∀ i j, reduction e (S j) (σ i) = reduction e (S i) (σ j)) :
    Consistent (fun i => reduction e (S i)) σ ∧
      (∀ i, reduction e (S i) 1 = 1) ∧
      ∀ i X Y, (reduction e (S i) X*Y).trace = (X*reduction e (S i) Y).trace :=
  ⟨⟨fun _ => idem e _,hf,fun _ _ => commute e _ _,ha,hd,
    fun _ => preserves_trace e _,fun _ => preserves_hermitian e _⟩,
    fun _ => maps_one e _,fun _ => hs_pair e _⟩


omit [∀ i, Nonempty (A i)] in
private lemma fixed_diag (X : M) (hf : ∀ i, eraseAt e i X = X)
    (x y : Fin d) : X x x = X y y := by
  suffices hh : ∀ S : Finset I, ∀ z : Fin d, (∀ i ∉ S, e z i = e y i) → X z z = X y y by
    exact hh Finset.univ x (by simp)
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro z hz
    have he : z = y := e.injective (funext fun i => hz i (by simp))
    rw [he]
  | insert i S _ ih =>
    intro z hz
    let w := put e i (e y i) z
    have hw : X w w = X y y := ih w (by
      intro j hj
      by_cases h : j = i
      · subst j; simp [w,put]
      simpa [w,put,h] using hz j (by simp [h,hj]))
    rw [← hw,← hf i]
    simp [entry,w,put]

omit [∀ i, Nonempty (A i)] in
private lemma all_fixed [NeZero d] (X : M) (ht : X.trace = 1)
    (hf : ∀ i, eraseAt e i X = X) : X = centre d := by
  have hd (x : Fin d) : X x x = (d:ℂ)⁻¹ := by
    have h : (d:ℂ)*X x x = 1 := by
      rw [← ht,trace]
      simp [diag,fixed_diag e X hf _ x]
    exact eq_inv_of_mul_eq_one_right h
  ext x y
  by_cases h : x = y
  · subst y; simp [hd,centre]
  obtain ⟨i,hi⟩ : ∃ i, e x i ≠ e y i := by
    by_contra! he
    exact h (e.injective (funext he))
  rw [← hf i,entry]
  simp [hi,centre,one_apply,h]

private lemma separated [NeZero d] (S T : Finset I) (hst : Disjoint S T)
    (X : M) (ht : X.trace = 1) : reduction e T (reduction e S X) = centre d := by
  unfold reduction
  apply all_fixed e
  · rw [preserves_trace,preserves_trace,ht]
  · intro i
    by_cases hi : i ∈ T
    · have hn := Finset.disjoint_right.mp hst hi
      rw [← pass,erased e _ _ (by simpa using hn)]
    exact erased e _ i (by simpa using hi) _

/-- Proposition 1, for arbitrary disjoint sets of sites. The supplied
target is already extended on the complement. -/
public theorem preserve_disjoint [NeZero d] (S T : Finset I) (hst : Disjoint S T)
    (X Y : M) (hx : X.trace = 1) (hy : Y.trace = 1) (hf : reduction e S Y = Y) :
    reduction e T (X - reduction e S X + Y) = reduction e T X := by
  have h := separated e S T hst Y hy
  rw [hf] at h
  rw [map_add,map_sub,separated e S T hst X hx,h,sub_add_cancel]

end
end QatlibQuantumMeasurement.Papers.MarginalFix22
