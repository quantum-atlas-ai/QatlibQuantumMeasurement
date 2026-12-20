module

public import QatlibQuantumMeasurement.Papers.SymMaxEnt21.Auxiliary
public import QatlibQuantumMeasurement.Papers.Toth10.PermutationalInvariance
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases

/-!
# Independent exchange constraints

We evaluate the auxiliary table on arbitrary real Pauli coordinates,
before imposing unit trace. Vanishing is equivalent to constancy of
those coordinates on every word-count fiber.
-/

open Matrix Finset
namespace QatlibQuantumMeasurement.Papers.SymMaxEnt21
open Toth10
noncomputable section
local notation "W" => Fin 3 → Fin 4
local notation "M" => Matrix (QubitBasis 3) (QubitBasis 3) ℂ
local notation "G" => Equiv.Perm (Fin 3)

/-- Exchange of sites 1 and 2 or 1 and 3. -/
@[expose] public def exchange (i : Fin 2) : G := Equiv.swap 0 i.succ

private lemma inv_swap (i : Fin 2) : (exchange i)⁻¹ = exchange i := by
  simp [exchange]

private lemma herm (i : Fin 2) : (permMatrix 3 (exchange i)).IsHermitian := by
  rw [IsHermitian,permMatrix_conjTranspose,inv_swap]

/-- Coordinates run over all 64 Pauli words. -/
@[expose] public def expansion (x : (W) → ℝ) : M := ∑ w, x w • pauliWord w

private lemma herm_expansion (x : (W) → ℝ) : (expansion x).IsHermitian := by
  have h (w : W) := (pauliWord_orthonormal w w 1).1
  simp [IsHermitian,expansion,conjTranspose_sum,h]

private lemma coeff (x : (W) → ℝ) (w : W) :
    (expansion x * pauliWord w).trace = ↑(x w)*8 := by
  have h (v : W) := (pauliWord_orthonormal v w 1).2.2.1
  norm_num [expansion,sum_mul,Matrix.smul_mul,trace_sum,h,Complex.real_smul,ite_mul,mul_ite]

private lemma swap_iff (x : (W) → ℝ) (i : Fin 2) :
    expansion x * permMatrix 3 (exchange i) = permMatrix 3 (exchange i) * expansion x ↔
    ∀ w, x (w ∘ exchange i) = x w := by
  let s := exchange i
  let U := permMatrix 3 s
  rw [← conjugation_iff _ _ (permMatrix_conjTranspose_mul 3 s) (permMatrix_mul_conjTranspose 3 s)]
  have hs : Uᴴ = U := herm i
  have hu (w : W) : U * pauliWord w * Uᴴ = pauliWord (w ∘ s) := by
    simpa only [s,inv_swap] using (pauliWord_orthonormal w w s).2.2.2
  constructor
  · intro he w
    have ht := coeff x (w ∘ s)
    rw [← hu,← Matrix.mul_assoc,← Matrix.mul_assoc,trace_mul_comm,hs,
      ← Matrix.mul_assoc,← Matrix.mul_assoc] at ht
    change U * expansion x * Uᴴ = expansion x at he
    rw [hs] at he
    rw [he,coeff] at ht
    exact Complex.ofReal_injective (mul_right_cancel₀ (by norm_num) ht.symm)
  · intro hx
    change U * expansion x * Uᴴ = expansion x
    simp only [expansion,Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,hu]
    let e : Equiv.Perm (W) := Equiv.arrowCongr s.symm (Equiv.refl (Fin 4))
    refine Eq.trans ?_ (Equiv.sum_comp e (fun w => x w • pauliWord w))
    refine sum_congr rfl fun w _ => ?_
    change x w • pauliWord (w ∘ s) = x (w ∘ s) • pauliWord (w ∘ s)
    rw [show x (w ∘ s) = x w from hx w]

private def liftCounts : (CountTuple4 3 → ℝ) →ₗ[ℝ] ((W) → ℝ) where
  toFun f w := f (wordCounts w)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private lemma generated (x : (W) → ℝ) :
    (∀ i w, x (w ∘ exchange i) = x w) ↔ x ∈ LinearMap.range liftCounts := by
  constructor
  · intro h
    have closed (g k : G) (hg : ∀ w, x (w ∘ g) = x w) (hk : ∀ w, x (w ∘ k) = x w) :
        ∀ w, x (w ∘ (g*k)) = x w := fun w => (hk (w ∘ g)).trans (hg w)
    have all (g : G) : ∀ w, x (w ∘ g) = x w := by
      have enum : ∀ p : G, p = 1 ∨ p = exchange 0 ∨ p = exchange 1 ∨
          p = exchange 0 * exchange 1 ∨ p = exchange 1 * exchange 0 ∨
          p = (exchange 0 * exchange 1) * exchange 0 := by decide
      rcases enum g with rfl|rfl|rfl|rfl|rfl|rfl
      · exact fun _ => rfl
      · exact h 0
      · exact h 1
      · exact closed _ _ (h 0) (h 1)
      · exact closed _ _ (h 1) (h 0)
      · exact closed _ _ (closed _ _ (h 0) (h 1)) (h 0)
    choose f hf using fun c : CountTuple4 3 => exists_word_of_countTuple c
    refine ⟨x ∘ f,?_⟩
    funext w
    obtain ⟨g,hg⟩ := exists_perm_of_wordCounts_eq (hf (wordCounts w))
    exact ((all g _).symm).trans (congrArg x hg)
  · rintro ⟨f,rfl⟩ i w
    exact congrArg f (wordCounts_comp_perm w (exchange i))

/-- Equation (4) evaluated on the three-qubit Hermitian model. -/
@[expose] public def table {J : Type*} (O : J → M) :
    ((W) → ℝ) →ₗ[ℝ] (Fin 2 → J → ℂ) where
  toFun x i j := (auxiliary (permMatrix 3 (exchange i)) (O j) * expansion x).trace
  map_add' x y := by
    ext i j
    simp [expansion,add_smul,sum_add_distrib,mul_add]
  map_smul' r x := by
    ext i j
    simp [expansion,mul_smul,← smul_sum]

/-- Section IV. The two sets of commutators impose 44 independent
real constraints on the 64 coordinates, for every test basis. -/
public theorem independent_count {J : Type*} [Fintype J] (O : J → M)
    (spans : ∀ H : M, H.IsHermitian → ∃ c : J → ℝ, H = ∑ j, c j • O j) :
    Module.finrank ℝ (LinearMap.range (table O)) = 44 ∧
    Module.finrank ℝ (LinearMap.ker (table O)) = 20 := by
  have he : LinearMap.ker (table O) = LinearMap.range liftCounts := by
    ext x
    rw [LinearMap.mem_ker,← generated]
    change (fun i j => (auxiliary (permMatrix 3 (exchange i)) (O j) * expansion x).trace) = 0 ↔ _
    simp only [funext_iff,Pi.zero_apply]
    rw [constraint_family (herm_expansion x) _ herm O spans]
    exact forall_congr' (swap_iff x)
  have hi : Function.Injective liftCounts := by
    intro f g h
    funext c
    obtain ⟨w,rfl⟩ := exists_word_of_countTuple c
    exact congrFun h w
  have hk : Module.finrank ℝ (LinearMap.ker (table O)) = 20 := by
    rw [he,LinearMap.finrank_range_of_inj hi,Module.finrank_pi,card_countTuple4]
    decide
  have hr := LinearMap.finrank_range_add_finrank_ker (table O)
  rw [hk,Module.finrank_pi,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin] at hr
  exact ⟨by omega,hk⟩

/-- Section III needs a Hermitian choice of generators for its
observable construction. The order-four phase gate is unitary but
its commutator test with X is not Hermitian. -/
public theorem discrete_generator :
    ∃ Q O : Matrix (Fin 2) (Fin 2) ℂ, Qᴴ * Q = 1 ∧ Q * Qᴴ = 1 ∧ Q ^ 4 = 1 ∧
      O.IsHermitian ∧ ¬(auxiliary Q O).IsHermitian := by
  let Q : Matrix (Fin 2) (Fin 2) ℂ := !![1,0;0,Complex.I]
  let O : Matrix (Fin 2) (Fin 2) ℂ := !![0,1;1,0]
  refine ⟨Q,O,?_,?_,?_,?_,?_⟩
  · ext i j;fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two];all_goals norm_num [Q,Matrix.one_apply,Complex.I_mul_I]
  · ext i j;fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two];all_goals norm_num [Q,Matrix.one_apply,Complex.I_mul_I]
  · rw [show 4=2+2 from rfl,pow_add,sq]
    ext i j;fin_cases i <;> fin_cases j <;> simp only [Matrix.mul_apply,Fin.sum_univ_two];all_goals norm_num [Q,Matrix.one_apply,Complex.I_mul_I]
  · ext i j;fin_cases i <;> fin_cases j <;> simp [O]
  · intro h
    have hn := congrArg Complex.re (h.apply 0 1)
    simp only [auxiliary,Matrix.smul_apply,Matrix.sub_apply,Matrix.mul_apply,Fin.sum_univ_two] at hn
    norm_num [Q,O] at hn

end
end QatlibQuantumMeasurement.Papers.SymMaxEnt21
