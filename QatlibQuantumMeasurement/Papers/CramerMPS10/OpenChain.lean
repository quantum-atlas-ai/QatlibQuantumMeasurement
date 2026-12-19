module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

/-!
# The open ends in Eqs. (10) and (17)–(19)

Each physical index below labels a whole block. The two-site image in
Eq. (19) means that fixing all the other letters gives a matrix-product
slice with some auxiliary coefficient matrix. Injectivity of each
interior block makes the two overlapping representations compatible.
Bond dimensions may depend on the position.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.CramerMPS10

/-- Intersection step. A product on the left and an independent
two-block condition on the right join across a spanning middle tensor. -/
private theorem join_blocks {X Y Z B C D : Type*} [Fintype B] [Fintype C] [Fintype D]
    (P : X → B → ℂ) (M : Y → Matrix B C ℂ) (R : Z → Matrix C D ℂ)
    (L : Z → C → ℂ) (W : X → Matrix D B ℂ)
    (hinj : ∀ T : Matrix B C ℂ, (∀ y, ∑ i, ∑ j, M y i j * T i j = 0) → T = 0)
    (hc : ∀ x y z, (∑ i, ∑ j, P x i * M y i j * L z j) =
      ∑ i, ∑ j, ∑ k, M y i j * R z j k * W x k i) :
    ∃ v : D → ℂ, ∀ x y z, (∑ i, ∑ j, P x i * M y i j * L z j) =
      ∑ i, ∑ j, ∑ k, P x i * M y i j * R z j k * v k := by
  by_cases h : ∀ x i, P x i = 0
  · exact ⟨0,by simp [h]⟩
  push Not at h
  obtain ⟨x,i,hi⟩ := h
  have eq (z : Z) : (Matrix.of fun a j => (P x a * L z j - ∑ k, R z j k * W x k a)) =
      (0 : Matrix B C ℂ) := by
    apply hinj
    intro y
    simp only [of_apply,mul_sub,Finset.mul_sum,Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    simpa only [mul_assoc,mul_left_comm,mul_comm] using hc x y z
  refine ⟨fun k => W x k i / P x i,fun u y z => ?_⟩
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun j _ => ?_
  have he : L z j = (∑ k, R z j k * W x k i) / P x i := by
    rw [eq_div_iff hi,mul_comm]
    exact sub_eq_zero.mp (congrFun (congrFun (eq z) i) j)
  rw [he,div_eq_mul_inv,Finset.sum_mul,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  ring

variable {X : Type*} {B : ℕ → Type*} [∀ i, Fintype (B i)]

/-- Row of the partial product of k blocked tensors, with an initial
one-dimensional left bond. -/
@[expose] public noncomputable def partialRow
    (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    (s : ℕ → X) : (k : ℕ) → B k → ℂ
  | 0 => fun _ => 1
  | k+1 => fun j => ∑ i, partialRow A s k i * A k (s k) i j

/-- The local support condition for every adjacent pair in the open
chain. The complementary labels index the different matrix slices. -/
@[expose] public def InLocalSupport
    (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    (n : ℕ) (F : (ℕ → X) → ℂ) : Prop :=
  ∀ i, i+2 ≤ n → ∀ s : ℕ → X, ∃ W : Matrix (B (i+2)) (B i) ℂ, ∀ x y,
    F (fun r => if r = i then x else if r = i+1 then y else s r) =
      ∑ a, ∑ b, ∑ c, A i x a b * A (i+1) y b c * W c a

private def splice (k : ℕ) (s t : ℕ → X) (i : ℕ) := if i < k then s i else t i

private theorem row_congr (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    {s t : ℕ → X} (k : ℕ) (h : ∀ r < k, s r = t r) : partialRow A s k = partialRow A t k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [partialRow,partialRow,ih (fun r hr => h _ (by omega)),h k (by omega)]

private theorem extend_row (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    (s : ℕ → X) (k : ℕ) (v : B (k+1) → ℂ) :
    (∑ j, partialRow A s (k+1) j * v j) =
      ∑ i, ∑ j, partialRow A s k i * A k (s k) i j * v j := by
  simp only [partialRow,Finset.sum_mul]
  exact Finset.sum_comm

private theorem extend_twice (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    (s : ℕ → X) (k : ℕ) (v : B (k+2) → ℂ) :
    (∑ l, partialRow A s (k+2) l * v l) =
      ∑ i, ∑ j, ∑ l, partialRow A s k i * A k (s k) i j * A (k+1) (s (k+1)) j l * v l := by
  rw [extend_row]
  simp only [partialRow,Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  exact Finset.sum_comm

/-- Dual form of the spanning condition (17). -/
@[expose] public def SpansMiddle
    (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ) (n : ℕ) : Prop :=
  ∀ k, 0 < k → k+2 ≤ n → ∀ T : Matrix (B k) (B (k+1)) ℂ,
    (∀ y, ∑ i, ∑ j, A k y i j * T i j = 0) → T = 0

private theorem prefix_support [Unique (B 0)] {n : ℕ} (hn : 2 ≤ n)
    {A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ} (ha : SpansMiddle A n)
    {F : (ℕ → X) → ℂ} (hf : InLocalSupport A n F) :
    ∀ k, k+2 ≤ n → ∀ t : ℕ → X, ∃ v : B (k+2) → ℂ, ∀ s : ℕ → X,
      F (splice (k+2) s t) = ∑ j, partialRow A s (k+2) j * v j := by
  intro k
  induction k with
  | zero =>
    intro _ t
    obtain ⟨W,hw⟩ := hf 0 hn t
    refine ⟨fun c => W c default, fun s => ?_⟩
    have he : splice 2 s t = (fun r => if r = 0 then s 0 else if r = 0+1 then s 1 else t r) := by
      funext r
      unfold splice
      by_cases h : r < 2
      · interval_cases r <;> simp
      · simp [h,show r ≠ 0 by omega,show r ≠ 1 by omega]
    rw [he,hw,extend_twice]
    simp only [Fintype.sum_unique,partialRow,one_mul]
  | succ k ih =>
    intro hk t
    let l := k+1
    let tail := fun z r => if r = l+1 then z else t r
    choose L hL using fun z => ih (by omega) (tail z)
    choose W hW using fun s => hf l hk (splice l s t)
    have hc (s : ℕ → X) (y z : X) :
        (∑ i, ∑ j, partialRow A s l i * A l y i j * L z j) =
          ∑ i, ∑ j, ∑ m, A l y i j * A (l+1) z j m * W s m i := by
      let u (r : ℕ) := if r = l then y else s r
      have eq : splice (l+1) u (tail z) =
          (fun r => if r = l then y else if r = l+1 then z else splice l s t r) := by
        funext r
        unfold splice u tail
        split_ifs <;> first | rfl | omega
      have hr : partialRow A u l = partialRow A s l :=
        row_congr _ _ (fun r hr => ite_eq_right (ne_of_lt hr))
      have hl := hL z u
      rw [eq,hW,extend_row,hr,show u l = y by simp [u]] at hl
      exact hl.symm
    obtain ⟨v,hv⟩ := join_blocks (fun s => partialRow A s l) (A l) (A (l+1))
      L W (ha l (by omega) hk) hc
    refine ⟨v,fun s => ?_⟩
    have e : splice (l+2) s t = splice (l+1) s (tail (s (l+1))) := by
      funext r
      unfold splice tail
      by_cases hb : r = l + 1
      · subst r; simp
      · have hh : r < l+2 ↔ r < l+1 := by omega
        simp [hb,hh]
    rw [e,hL,extend_row,hv,extend_twice]

/-- Uniqueness in the open-chain support of (18)–(19). The amplitude
depends only on the n physical labels. All the tested pairs are strictly
inside the open chain, and both end dimensions are one. -/
public theorem open_chain_unique [Nonempty X] [Unique (B 0)] {n : ℕ} [Unique (B n)]
    (hn : 2 ≤ n) {A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ} (ha : SpansMiddle A n)
    {F : (ℕ → X) → ℂ} (hf : InLocalSupport A n F)
    (hfin : ∀ s t, (∀ i < n, s i = t i) → F s = F t) :
    ∃ c : ℂ, ∀ s, F s = c * partialRow A s n default := by
  obtain ⟨k,rfl⟩ : ∃ k, n = k+2 := ⟨n-2, by omega⟩
  obtain ⟨v,hv⟩ := prefix_support hn ha hf k le_rfl (fun _ => Classical.arbitrary X)
  refine ⟨v default,fun s => ?_⟩
  have he := hv s
  rw [hfin (splice (k+2) s (fun _ => Classical.arbitrary X)) s (fun i hi => ite_eq_left hi),Fintype.sum_unique,mul_comm] at he
  exact he

private theorem suffix (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ)
    {k n : ℕ} (h : k ≤ n) (s : ℕ → X) (v : B n → ℂ) :
    ∃ w : B k → ℂ, ∀ u : ℕ → X,
      (∑ i, partialRow A (splice k u s) n i * v i) = ∑ j, partialRow A u k j * w j := by
  induction n, h using Nat.le_induction with
  | base =>
    refine ⟨v,fun u => ?_⟩
    rw [row_congr A (s := splice k u s) (t := u) k (fun i hi => ite_eq_left hi)]
  | succ n hn ih =>
    obtain ⟨w,hw⟩ := ih (fun j => ∑ i, A n (s n) j i * v i)
    refine ⟨w,fun u => ?_⟩
    rw [extend_row,← hw]
    simp only [splice,ite_eq_right (not_lt.mpr hn),Finset.mul_sum,mul_assoc]

/-- The open-boundary product belongs to every adjacent support. This
gives existence along with the uniqueness statement above. -/
public theorem open_chain_in_support {n : ℕ} [Unique (B n)]
    (A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ) :
    InLocalSupport A n (fun s => partialRow A s n default) := by
  intro k hk s
  obtain ⟨w,hw⟩ := suffix A hk s (fun _ => 1)
  refine ⟨Matrix.of (fun c a => partialRow A s k a * w c), fun x y => ?_⟩
  let u (r : ℕ) := if r = k then x else if r = k+1 then y else s r
  have hu : splice (k+2) u s = u := by
    funext r
    unfold splice u
    split_ifs <;> first | rfl | omega
  have hr : partialRow A u k = partialRow A s k := by
    apply row_congr
    intro i hi
    simp [u,ne_of_lt hi,show i ≠ k+1 by omega]
  have e := hw u
  rw [hu,Fintype.sum_unique,mul_one,extend_twice,hr,
    show u k = x by simp [u],show u (k+1) = y by simp [u]] at e
  simpa only [of_apply,mul_assoc,mul_left_comm,mul_comm] using e

/-- Sufficient form of (17) in the actual blocked coordinates. Writing
every matrix unit as a linear combination gives the dual separation used
in the overlap argument. -/
public theorem middle_of_matrix_units [Fintype X] [∀ i, DecidableEq (B i)]
    {n : ℕ} {A : ∀ i : ℕ, X → Matrix (B i) (B (i+1)) ℂ}
    (h : ∀ k, 0 < k → k+2 ≤ n → ∀ (i : B k) (j : B (k+1)),
      ∃ w : X → ℂ, ∑ x, w x • A k x = Matrix.single i j 1) :
    SpansMiddle A n := by
  intro k hk hn T ht
  ext i j
  obtain ⟨w,hw⟩ := h k hk hn i j
  let test := fun M : Matrix (B k) (B (k+1)) ℂ => ∑ a, ∑ b, M a b * T a b
  have he : test (∑ x, w x • A k x) = 0 := by
    simp only [test,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul,Finset.sum_mul,mul_assoc]
    rw [Finset.sum_comm (f := fun a b => ∑ x, w x * (A k x a b * T a b))]
    simp_rw [Finset.sum_comm (s := Finset.univ (α := B k))
      (t := Finset.univ (α := X)),← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum,Finset.sum_comm (s := Finset.univ (α := B (k+1)))
      (t := Finset.univ (α := B k)),ht]
    simp
  rw [hw] at he
  simpa [test,Matrix.single_apply,ite_mul,ite_and] using he

end QatlibQuantumMeasurement.Papers.CramerMPS10
