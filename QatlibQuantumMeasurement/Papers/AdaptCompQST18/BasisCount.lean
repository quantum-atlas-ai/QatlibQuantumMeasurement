module

public import QatlibQuantumMeasurement.Papers.AdaptCompQST18.Support
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The basis count in Appendix A does not force uniqueness

In dimension three the two diagonal spaces can intersect only in scalars,
yet the second basis may miss an imaginary coherence within the support of
the target. This is exactly the case r²−r = d−1, where Appendix A invokes
a single additional basis. Injectivity after restriction would prevent
this example, but does not follow from independence of the two full bases.
-/

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.AdaptCompQST18

local notation "T" => Matrix (Fin 3) (Fin 3) ℂ

/-- Independence of all diagonal probability functionals apart from the
required sum-to-one relation for each basis. -/
public def independentDiagonalSpaces (U : T) : Prop :=
  ∀ x y : Fin 3 → ℂ, diagonal x = U * diagonal y * Uᴴ →
    ∃ c, ∀ j, x j = c ∧ y j = c

private lemma independent_of_nonzero (U : T) (hu : Uᴴ * U = 1)
    (hn : ∀ i j, U i j ≠ 0) : independentDiagonalSpaces U := by
  intro x y he
  have hm : diagonal x * U = U * diagonal y := by
    rw [he, Matrix.mul_assoc, hu, Matrix.mul_one]
  have hall (i j : Fin 3) : x i = y j := by
    have h := congrArg (fun A : T => A i j) hm
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at h
    rw [mul_comm (U i j)] at h
    exact mul_right_cancel₀ (hn i j) h
  exact ⟨y 0, fun j => ⟨hall j 0, (hall 0 j).symm.trans (hall 0 0)⟩⟩

/-- Counterexample e001 to sufficiency of the raw setting count with
linearly independent bases. The target is diagonal of rank two and the
distinct compatible estimate is a pure state on the same support. -/
public theorem erratum_e001_two_bases :
    let U : T := !![1/3, -2/3, -2/3; -2/3, 1/3, -2/3; -2/3, -2/3, 1/3]
    let ρ : T := diagonal ![1/2, 1/2, 0]
    let v : Fin 3 → ℂ := ![1, Complex.I, 0]
    let σ : T := (1/2 : ℝ) • vecMulVec v (star v)
    kZero 3 2 = 2 ∧ Uᴴ * U = 1 ∧ independentDiagonalSpaces U ∧
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank = 2 ∧ σ.PosSemidef ∧ σ.trace = 1 ∧
    ρ ≠ σ ∧ ρ.diag = σ.diag ∧ (Uᴴ * ρ * U).diag = (Uᴴ * σ * U).diag := by
  classical
  intro U ρ v σ
  have hu : Uᴴ * U = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [U, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_succ, Matrix.one_apply, map_ofNat]
  have hn (i j) : U i j ≠ 0 := by fin_cases i <;> fin_cases j <;> norm_num [U]
  have he : σ = !![1/2, -Complex.I/2, 0; Complex.I/2, 1/2, 0; 0, 0, 0] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [σ, v, vecMulVec, Complex.real_smul]
    all_goals ring
  refine ⟨rfl, hu, independent_of_nonzero U hu hn, ?_, ?_, ?_,
    (posSemidef_vecMulVec_self_star v).smul (by norm_num : (0 : ℝ) ≤ 1/2),
    ?_, ?_, ?_, ?_⟩
  · apply PosSemidef.diagonal
    intro i
    fin_cases i <;> norm_num [Complex.nonneg_iff]
  · norm_num [ρ, Matrix.trace, Fin.sum_univ_succ]
  · unfold ρ
    rw [Matrix.rank_diagonal, Fintype.card_subtype]
    have hs : Finset.univ.filter (fun i : Fin 3 => (![1/2, 1/2, 0] : Fin 3 → ℂ) i ≠ 0) =
        {0,1} := by
      ext i
      fin_cases i <;> norm_num
    rw [hs]
    decide
  · rw [he]
    norm_num [Matrix.trace, Fin.sum_univ_succ]
  · rw [he]
    intro h
    have hc := congrArg (fun A : T => (A 1 0).im) h
    norm_num [ρ, Complex.div_ofNat_im] at hc
  · rw [he]
    ext i
    fin_cases i <;> norm_num [ρ]
  · rw [he]
    ext i
    fin_cases i <;>
      norm_num [ρ, U, Matrix.diag_apply, Matrix.conjTranspose_apply, Matrix.mul_apply,
        Fin.sum_univ_succ, Matrix.diagonal_apply, map_ofNat] <;> ring

end QatlibQuantumMeasurement.Papers.AdaptCompQST18
