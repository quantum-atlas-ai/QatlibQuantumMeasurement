module

public import QatlibQuantumMeasurement.Papers.GHZUnique25.GHZMarginals
public import QatlibQuantumMeasurement.Papers.GHZUnique25.RankReduction
import Mathlib.GroupTheory.Perm.Sign

/-!
# The rank-five conclusion in Appendix B

Every pair has vanishing antisymmetric weight. Positivity upgrades
that trace constraint to a column identity. The four-qubit matrix
therefore factors through the five Hamming weights.
-/

open Matrix Finset
open scoped ComplexOrder
namespace QatlibQuantumMeasurement.Papers.GHZUnique25
noncomputable section
local notation "M" => Matrix FourQubitBasis FourQubitBasis ℂ
local notation "B" => FourQubitBasis

private def sw (i j : Fin 4) : Equiv.Perm B :=
  Equiv.arrowCongr (Equiv.swap i j).symm (Equiv.refl Bool)

private lemma sw_apply (i j : Fin 4) (x : B) : sw i j x = x ∘ Equiv.swap i j := rfl

private lemma update (x : B) (i j : Fin 4) (h : i≠j) :
    Function.update (Function.update x i (x j)) j (x i) = sw i j x := by
  rw [sw_apply]
  funext k
  by_cases hi : k=i
  · subst k;simp [h]
  by_cases hj : k=j
  · subst k;simp
  simp [hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]

private lemma pair_trace (X : M) (i j : Fin 4) :
    (twoRDMMatrix i j X).trace = X.trace := by
  simp only [Matrix.trace,diag_apply,twoRDMMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x i,x j)]
  · simp
  · rintro ⟨a,b⟩ _ h
    exact ite_eq_right (fun e => h (Prod.ext e.1.symm e.2.symm))
  · simp

private lemma swap_trace (X : M) (i j : Fin 4) (h : i≠j) :
    (∑ p : Bool × Bool, twoRDMMatrix i j X p p.swap) = ∑ x, X x (sw i j x) := by
  simp only [twoRDMMatrix]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  rw [sum_eq_single (x i,x j)]
  · simp [update x i j h]
  · rintro ⟨a,b⟩ _ h
    exact ite_eq_right (fun e => h (Prod.ext e.1.symm e.2.symm))
  · simp

private lemma swap_kernel {ρ : M} (hρ : ρ.PosSemidef) (c : Fin 5 → ℂ)
    (i j : Fin 4) (h : i≠j) (hm : twoRDMMatrix i j ρ = twoRDM i j (symState c)) (x : B) :
    ρ *ᵥ (Pi.single x 1 - Pi.single (sw i j x) 1) = 0 := by
  have ht : (∑ x, ρ x (sw i j x)) = ρ.trace := by
    rw [← swap_trace ρ i j h,← pair_trace ρ i j,hm,twoRDM_symState_eq c h]
    apply sum_congr rfl
    rintro ⟨a,b⟩ _
    cases a <;> cases b <;> rfl
  have ht' : (∑ x, ρ (sw i j x) x) = ρ.trace := by
    have hg := Equiv.sum_comp (sw i j) (fun x => ρ x (sw i j x))
    have he (x : B) : sw i j (sw i j x) = x := by
      funext k;simp [sw_apply]
    simpa only [he,ht] using hg
  let v (x : B) : B → ℂ := Pi.single x 1 - Pi.single (sw i j x) 1
  have hz : (∑ x, star (v x) ⬝ᵥ ρ *ᵥ v x) = 0 := by
    simp only [v,mulVec_sub,mulVec_single_one,star_sub,Pi.star_single,star_one,
      sub_dotProduct,single_dotProduct,one_mul,Pi.sub_apply,Matrix.col_apply,sum_sub_distrib]
    rw [Equiv.sum_comp (sw i j) (fun x => ρ x x),ht,ht']
    change ρ.trace-ρ.trace-(ρ.trace-ρ.trace)=0
    ring
  exact hρ.dotProduct_mulVec_zero_iff.mp
    ((sum_eq_zero_iff_of_nonneg fun y _ => hρ.dotProduct_mulVec_nonneg (v y)).mp hz x (mem_univ x))

private lemma same_weight {x y : B} (he : hammingWeight x=hammingWeight y) :
    ∃ s : Equiv.Perm (Fin 4), x ∘ s = y := by
  have hc : ∀ b, Fintype.card {i // y i=b} = Fintype.card {i // x i=b} := by
    have ht : Fintype.card {i // y i=true} = Fintype.card {i // x i=true} := by
      simpa [Fintype.card_subtype,hammingWeight] using he.symm
    intro b
    cases b
    · have hv := congrArg (fun k => Fintype.card (Fin 4)-k) ht
      simpa only [← Fintype.card_subtype_compl,Bool.not_eq_true] using hv
    · exact ht
  let e (b : Bool) := Fintype.equivOfCardEq (hc b)
  let s := (Equiv.sigmaFiberEquiv y).symm.trans
    ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaFiberEquiv x))
  exact ⟨s,funext fun i => (e (y i) ⟨i,rfl⟩).2⟩

/-- Theorem 6. The compatible density itself has rank at most five.
It can serve as the representative preserving every listed expectation
and the overlap with the target. -/
public theorem rank_five (ρ : M) (hρ : IsFourQubitDensity ρ) (c : Fin 5 → ℂ)
    (hm : ∀ i j : Fin 4, i ≠ j → twoRDMMatrix i j ρ = twoRDM i j (symState c)) :
    ∃ σ : M, IsFourQubitDensity σ ∧ σ.rank ≤ 5 ∧
      (∀ A : M, (A*σ).trace=(A*ρ).trace) ∧
      (pureDensity (symState c)*σ).trace = (pureDensity (symState c)*ρ).trace := by
  refine ⟨ρ,hρ,?_,fun _ => rfl,rfl⟩
  have hs (z x : B) (s : Equiv.Perm (Fin 4)) : ρ z (x ∘ s)=ρ z x := by
    induction s using Equiv.Perm.swap_induction_on' with
    | one => rfl
    | mul_swap s i j h ih =>
      have hz := swap_kernel hρ.1 c i j h (hm i j h) (x ∘ s)
      rw [mulVec_sub,mulVec_single_one,mulVec_single_one,sub_eq_zero] at hz
      exact (congrFun hz z).symm.trans ih
  let k (x : B) : Fin 5 := ⟨hammingWeight x,by
    have hv := card_filter_le univ (fun i : Fin 4 => x i=true)
    simp only [card_univ,Fintype.card_fin] at hv
    exact Nat.lt_succ_of_le hv⟩
  let A : Matrix B (Fin 5) ℂ := Matrix.of fun z i =>
    if h : ∃ x, k x = i then ρ z h.choose else 0
  have he : ρ = A.submatrix id k := by
    ext z x
    have h : ∃ y, k y=k x := ⟨x,rfl⟩
    obtain ⟨s,hg⟩ := same_weight (x:=x) (y:=h.choose) (congrArg Fin.val h.choose_spec.symm)
    simp only [Matrix.submatrix_apply,id,A,Matrix.of_apply,dite_eq_left h]
    rw [← hg,hs]
  rw [he]
  exact (A.rank_submatrix_le _ _).trans (A.rank_le_card_width.trans (Fintype.card_fin _).le)
local notation "D" => Matrix Bool Bool ℂ
local notation "T" => Matrix (Bool × Bool) (Bool × Bool) ℂ

private lemma pair_invariance {ρ H : M} (hρ : ρ.PosSemidef) (c : Fin 5 → ℂ)
    (i j : Fin 4) (h : i≠j) (hm : twoRDMMatrix i j ρ = twoRDM i j (symState c))
    (hR : ∀ v, ρ *ᵥ v = 0 → H *ᵥ v = 0) (hL : ∀ v, ρ *ᵥ v = 0 → Hᴴ *ᵥ v = 0) :
    let t := twoRDMMatrix i j H
    (∀ p q, t p q.swap = t p q) ∧ (∀ p q, t p.swap q = t p q) := by
  have he (A : M) (hz : ∀ v, ρ *ᵥ v = 0 → A *ᵥ v = 0) (z x : B) :
      A z (sw i j x) = A z x := by
    have hv := hz _ (swap_kernel hρ c i j h hm x)
    rw [mulVec_sub,mulVec_single_one,mulVec_single_one,sub_eq_zero] at hv
    exact (congrFun hv z).symm
  have hrow (x z : B) : H (sw i j x) z = H x z := by
    exact star_injective (he Hᴴ hL z x)
  let b (x : B) (q : Bool × Bool) := Function.update (Function.update x i q.1) j q.2
  have hcol (x : B) (q : Bool × Bool) : b x q.swap = sw i j (b x q) := by
    rw [← update _ _ _ h]
    funext k
    by_cases hi : k=i
    · subst k;simp [b,h]
    by_cases hj : k=j
    · subst k;simp [b,h]
    simp [b,hi,hj]
  have hrest (x : B) (q : Bool × Bool) : b (sw i j x) q = b x q := by
    funext k
    by_cases hi : k=i
    · subst k;simp [b,h]
    by_cases hj : k=j
    · subst k;simp [b]
    simp [b,sw_apply,hi,hj,Equiv.swap_apply_of_ne_of_ne hi hj]
  intro t
  constructor
  · intro p q
    apply sum_congr rfl
    intro x _
    change (if _ then H x (b x q.swap) else 0) = if _ then H x (b x q) else 0
    rw [hcol,he _ hR]
  · intro p q
    simp only [t,twoRDMMatrix]
    rw [← Equiv.sum_comp (sw i j)]
    apply sum_congr rfl
    intro x _
    change (if _ then H (sw i j x) (b (sw i j x) q) else 0) = if _ then H x (b x q) else 0
    rw [hrest,hrow]
    simp [sw_apply,and_comm]

/-- Tr((A⊗B) R) in the two retained coordinates. -/
@[expose] public def moment (R : T) (A B' : D) :=
  ∑ p : Bool × Bool, ∑ q : Bool × Bool, A p.1 q.1 * B' p.2 q.2 * R q p

@[expose] public def pauliX : D := Matrix.of fun i j => if i=j then 0 else 1
@[expose] public def pauliY : D := Matrix.of fun i j =>
  if i=j then 0 else if i then Complex.I else -Complex.I
@[expose] public def pauliZ : D := Matrix.of fun i j =>
  if i=j then (if i then -1 else 1) else 0

/-- Theorem 5. Exchanging the two local factors covers the six single
and mixed comparisons. The last equality is the diagonal sum rule.
Support on the subspace is imposed on both sides of H. -/
public theorem pauli_constraints {ρ H : M} (hρ : ρ.PosSemidef) (c : Fin 5 → ℂ)
    (i j : Fin 4) (h : i≠j) (hm : twoRDMMatrix i j ρ = twoRDM i j (symState c))
    (hR : ∀ v, ρ *ᵥ v = 0 → H *ᵥ v = 0) (hL : ∀ v, ρ *ᵥ v = 0 → Hᴴ *ᵥ v = 0) :
    let t := twoRDMMatrix i j H
    (∀ A C : D, moment t A C = moment t C A) ∧
    H.trace = moment t pauliX pauliX + moment t pauliY pauliY + moment t pauliZ pauliZ := by
  intro t
  obtain ⟨hc,hr⟩ := pair_invariance hρ c i j h hm hR hL
  change ∀ p q, t p q.swap = t p q at hc
  change ∀ p q, t p.swap q = t p q at hr
  constructor
  · intro A C
    unfold moment
    rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
    apply sum_congr rfl
    intro p _
    rw [← Equiv.sum_comp (Equiv.prodComm Bool Bool)]
    apply sum_congr rfl
    intro q _
    simp [hr,hc,mul_comm]
  · rw [← pair_trace H i j]
    change t.trace = _
    have h1 := hc (true,false) (true,false)
    have h2 := hc (false,true) (false,true)
    norm_num [moment,pauliX,pauliY,pauliZ,Fintype.sum_prod_type,Matrix.trace,
      Complex.I_mul_I] at h1 h2 ⊢
    rw [h1,h2]
    ring

end
end QatlibQuantumMeasurement.Papers.GHZUnique25
