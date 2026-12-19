module

public import QatlibQuantumMeasurement.Papers.LeastBiasQST15.MissingBasis

/-!
# The vanishing term in (3.20)

The first two computational coordinates give the state of (3.18).
For a tensor product of two Pauli Y bases the additional contribution
vanishes identically. We check the two measured settings directly.
-/

open Matrix Finset
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15
noncomputable section
local notation "T" => Matrix (Fin 4) (Fin 4) ℂ

private def v : Fin 4 → Fin 4 → ℂ := !![
  1,Complex.I,Complex.I,-1; 1,-Complex.I,Complex.I,1;
  1,Complex.I,-Complex.I,1; 1,-Complex.I,-Complex.I,-1]

private def Y (i : Fin 4) : T := (1/4:ℝ) • vecMulVec (v i) (star (v i))

private lemma inner (i j : Fin 4) : star (v i) ⬝ᵥ v j = if i=j then 4 else 0 := by
  fin_cases i <;> fin_cases j <;>
    norm_num [dotProduct,Fin.sum_univ_four,v,Complex.I_mul_I]

private lemma condY : FastSimple19.BasisData Y := by
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Fin.sum_univ_four,Y,v,vecMulVec_apply,Matrix.one_apply,Complex.real_smul,Complex.I_mul_I]
  · intro i
    simp only [Y,trace_smul,trace_vecMulVec]
    rw [dotProduct_comm,inner]
    norm_num [Complex.real_smul]
  · intro i j
    unfold Y
    rw [Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec]
    simp only [trace_smul,trace_vecMulVec]
    rw [dotProduct_smul,dotProduct_comm (v i) (star (v j)),inner,inner]
    by_cases h : i=j
    · subst j;norm_num [Complex.real_smul]
    · norm_num [h]

/-- The superposition in (3.18) does not always witness nonpositivity
for two measured bases. Both bases are mutually unbiased and the
returned estimate is a density operator. -/
public theorem second_basis_exception :
    ∃ E : Fin (4+1) → Fin 4 → T,
      (∀ i, E 0 i = single i i 1) ∧ FastSimple19.BasisData (E 1) ∧
      (∀ i, (E 1 i).PosSemidef) ∧ (∀ i j, (E 0 i * E 1 j).trace = 1/4) ∧
      physical (pair 0 1 true : T) ∧
      (∀ i, (pair 0 1 true * E 1 i).trace = 1/4) ∧
      physical (projection E {0,1} (pair 0 1 true)) := by
  let E : Fin (4+1) → Fin 4 → T := fun a i => if a=0 then single i i 1 else Y i
  have hp : ∀ i, (pair 0 1 true * Y i).trace = 1/4 := by
    intro i
    unfold pair Y
    simp only [ite_true,Matrix.smul_mul,Matrix.mul_smul,vecMulVec_mul_vecMulVec,
      trace_smul,trace_vecMulVec,dotProduct_smul]
    fin_cases i <;> norm_num [dotProduct,Fin.sum_univ_four,v,Complex.real_smul] <;>
      ring_nf <;> norm_num [Complex.I_sq]
  have hs : physical (pair 0 1 true : T) := by
    refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2),?_⟩
    norm_num [pair,trace_vecMulVec,dotProduct,Fin.sum_univ_four,Complex.real_smul]
  refine ⟨E,fun i => rfl,condY,fun i =>
    (posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/4),?_,hs,hp,?_⟩
  · intro i j
    change (single i i (1:ℂ) * Y j).trace = _
    rw [trace_single_mul]
    fin_cases i <;> fin_cases j <;>
      norm_num [Y,v,vecMulVec_apply,Complex.real_smul,Complex.I_mul_I]
  · have h0 (i : Fin 4) (x : ℂ) :
        (pair 0 1 true * single i i x).trace = x * (pair 0 1 true : T) i i := by
      simp [trace_mul_single,mul_comm]
    have hv : (∑ i, (pair 0 1 true * E 1 i).trace • E 1 i) = (1/4:ℂ) • (1:T) := by
      change (∑ i, (pair 0 1 true * Y i).trace • Y i) = _
      simp only [hp,← Finset.smul_sum,condY.resolution]
    have hz : projection E {0,1} (pair 0 1 true) = diagonal (fun i => (pair 0 1 true : T) i i) := by
      unfold projection
      rw [Finset.sum_insert (by decide),Finset.sum_singleton,hv]
      have hcard : ({0,1} : Finset (Fin (4+1))).card=2 := by decide
      rw [hcard,add_comm (∑ i, _),← add_assoc,← add_smul]
      norm_num
      ext i j
      simp [E,Matrix.sum_apply,h0,Matrix.single_apply,diagonal_apply]
      split_ifs with h
      · subst j;simp
      · have hb (x : Fin 4) : ¬ (x=i ∧ x=j) := fun ha => h (ha.1.symm.trans ha.2)
        simp [hb]
    rw [hz]
    exact ⟨posSemidef_diagonal_iff.mpr (fun _ => hs.1.diag_nonneg),by
      rw [trace_diagonal];exact hs.2⟩
end
end QatlibQuantumMeasurement.Papers.LeastBiasQST15
