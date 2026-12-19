module

public import QatlibQuantumMeasurement.Papers.PureUDA23.ProductUDA
import Mathlib.Data.Set.Finite.Basic

/-!
# Lemma 5, traceless correlations with no proper marginal

Choose two words differing at every site. An off-diagonal coherence
between them vanishes as soon as a single site is traced out. No
positivity claim about the perturbed product follows from this lemma.
-/

namespace QatlibQuantumMeasurement.Papers.PureUDA23

open Matrix

variable {I : Type*} [Fintype I] [DecidableEq I]
  (α : I → Type*) [∀ i, Fintype (α i)] [∀ i, DecidableEq (α i)] [∀ i, Nontrivial (α i)]

/-- Infinitely many different nonzero matrices, including when there
is just one site left outside the observed subsystem. -/
public theorem infinite_invisible (k : ℕ) (hk : k < Fintype.card I) :
    Set.Infinite {χ : Matrix (MultiBasis α) (MultiBasis α) ℂ |
      χ ≠ 0 ∧ χ.IsHermitian ∧ χ.trace = 0 ∧
        ∀ S : Finset I, S.card = k → reducedState S χ = 0} := by
  classical
  choose x y hxy using fun i => exists_pair_ne (α i)
  obtain ⟨i⟩ := Fintype.card_pos_iff.mp (Nat.zero_le _ |>.trans_lt hk)
  have hn : x ≠ y := fun h => hxy i (congrFun h i)
  let f : ℕ → Matrix (MultiBasis α) (MultiBasis α) ℂ :=
    fun n a b => if (a = x ∧ b = y) ∨ (a = y ∧ b = x) then (n:ℂ)+1 else 0
  have hin : Function.Injective f := by
    intro n m he
    have hs := congrFun (congrFun he x) y
    simpa [f] using hs
  refine (Set.infinite_range_of_injective hin).mono ?_
  rintro _ ⟨n,rfl⟩
  refine ⟨?_,?_,?_,?_⟩
  · intro hz
    have hs := congrFun (congrFun hz x) y
    have he : (n:ℂ)+1 = 0 := by simpa [f] using hs
    exact (show n + 1 ≠ 0 by omega) (by exact_mod_cast he)
  · ext a b
    change star (f n b a) = f n a b
    simp [f,or_comm,and_comm]
    split <;> simp
  · apply Finset.sum_eq_zero
    intro a _
    have h : ¬ ((a = x ∧ a = y) ∨ (a = y ∧ a = x)) := by grind
    simp [Matrix.diag,f,h]
  · intro S hS
    have hc : (Sᶜ : Finset I).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_compl,hS]
      omega)
    obtain ⟨j,hj⟩ := hc
    ext a b
    apply Finset.sum_eq_zero
    intro z _
    let u := (splitBasis α S).symm (a,z)
    let v := (splitBasis α S).symm (b,z)
    have he : u j = v j := by
      simp [u,v,splitBasis,Finset.mem_compl.mp hj]
    change f n u v = 0
    refine ite_eq_right ?_
    rintro (⟨h1,h2⟩|⟨h1,h2⟩) <;> rw [h1,h2] at he
    · exact hxy j he
    · exact hxy j he.symm

end QatlibQuantumMeasurement.Papers.PureUDA23
