module

public import QatlibQuantumMeasurement.Papers.LeastBiasQST15.Projection
public import Mathlib.Analysis.Matrix.Order

/-!
# Failure of positivity and of affine completion

In the omitted basis, all off-diagonal entries are fixed. Two
opposite coherent superpositions of a pair of coordinates have
the same mean data as every other pair. Positivity forces the
unused coordinate to have zero weight in both completions.
-/

open Matrix Finset
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15

noncomputable section
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "I" => Fin (d+1)

/-- Density inputs and physical completions. -/
@[expose] public def physical (X : M) := X.PosSemidef ∧ X.trace = 1

/-- The two phases of the equal superposition in the missing basis. -/
@[expose] public def pair (i j : Fin d) (b : Bool) : M :=
  let v := (Pi.single i 1 : Fin d → ℂ) + Pi.single j (if b then 1 else -1)
  (1/2:ℝ) • vecMulVec v (star v)

private lemma entries (i j : Fin d) (h : i ≠ j) (b : Bool) (s t : Fin d) :
    pair i j b s t =
    if s=t then (if s=i ∨ s=j then 1/2 else 0) else
    if s=i ∧ t=j ∨ s=j ∧ t=i then (if b then 1/2 else -(1/2)) else 0 := by
  simp only [pair,Matrix.smul_apply,vecMulVec_apply,Pi.add_apply,Pi.single_apply,Pi.star_apply]
  by_cases h1 : s=i <;> by_cases h2 : t=i <;> by_cases h3 : s=j <;> by_cases h4 : t=j <;>
    first | (exfalso;solve_by_elim) | (cases b <;> norm_num [Complex.real_smul, *] <;> grind)

private lemma state (i j : Fin d) (h : i≠j) (b : Bool) : physical (pair i j b) := by
  refine ⟨(posSemidef_vecMulVec_self_star _).smul (by norm_num : (0:ℝ) ≤ 1/2),?_⟩
  have he (k : Fin d) : pair i j b k k = (if k=i then 1/2 else 0) +
      (if k=j then 1/2 else 0) := by
    rw [entries _ _ h]
    by_cases hi : k=i
    · subst k;simp [h]
    · simp [hi]
  simp [Matrix.trace,Matrix.diag_apply,he,Finset.sum_add_distrib]
  norm_num

/-- Equation (3.17) for any d>2. The displayed vector is nonzero,
and a negative quadratic form rules out positivity. -/
public theorem negative_eigenvalue {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hd : 2<d) (a : I) (ha : ∀ i, E a i = single i i 1) (i j : Fin d) (h : i≠j) :
    let Y := projection E (univ.erase a) (pair i j false)
    let v := (Pi.single i 1 : Fin d → ℂ) + Pi.single j 1
    physical (pair i j false) ∧ v ≠ 0 ∧
    Y *ᵥ v = ((d:ℂ)⁻¹ - 1/2) • v ∧ (d:ℝ)⁻¹ - 1/2 < 0 ∧ ¬ Y.PosSemidef := by
  intro Y v
  have hp := state i j h false
  have hs := omit_one he (by omega) a ha _ hp.2
  have hv : Y *ᵥ v = ((d:ℂ)⁻¹ - 1/2) • v := by
    unfold v
    rw [mulVec_add,mulVec_single_one,mulVec_single_one]
    funext k
    simp only [Pi.add_apply,Pi.smul_apply,Matrix.col_apply,Y,hs,entries _ _ h]
    by_cases hi : k=i
    · subst k;simp [h,sub_eq_add_neg]
    by_cases hj : k=j
    · subst k;simp [h,h.symm,sub_eq_add_neg,add_comm]
    simp [hi,hj]
  have hc : (d:ℝ)⁻¹ - 1/2 < 0 := by
    have hg : 2 < (d:ℝ) := by exact_mod_cast hd
    rw [sub_neg,← one_div]
    exact one_div_lt_one_div_of_lt (by norm_num) hg
  have hn : v ≠ 0 := by
    intro hz
    have he := congrFun hz i
    simp [v,h] at he
  refine ⟨hp,hn,hv,hc,fun hy => ?_⟩
  have hx := hy.dotProduct_mulVec_nonneg v
  rw [hv,dotProduct_smul] at hx
  have hw : star v ⬝ᵥ v = 2 := by
    rw [show v = Pi.single i 1 + (Pi.single j 1 : Fin d → ℂ) from rfl,dotProduct_add,
      dotProduct_single,dotProduct_single]
    norm_num [h,h.symm]
  rw [hw,smul_eq_mul] at hx
  have hu := (Complex.nonneg_iff.mp hx).1
  have hf : ((d:ℂ)⁻¹ - 1/2)*2 = (↑(((d:ℝ)⁻¹-1/2)*2) : ℂ) := by push_cast;rfl
  rw [hf,Complex.ofReal_re] at hu
  linarith

local notation "T" => Matrix (Fin 3) (Fin 3) ℂ

private lemma support (i j k : Fin 3) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (b : Bool) (X : T) (hx : physical X) (he : X i j = pair i j b i j)
    (hf : X j i = pair i j b j i) : (X k k).re = 0 := by
  have hu : ({i,j,k} : Finset (Fin 3)) = univ := by
    apply eq_univ_of_card
    simp [h,hi.symm,hj.symm]
  have ht := hx.2
  rw [Matrix.trace,← hu] at ht
  simp [h,hi.symm,hj.symm] at ht
  have htr := congrArg Complex.re ht
  simp at htr
  have hn := (Complex.nonneg_iff.mp (hx.1.diag_nonneg (i:=k))).1
  have hp : 1 ≤ (X i i).re + (X j j).re := by
    cases b
    · have hq := hx.1.dotProduct_mulVec_nonneg
        ((Pi.single i 1 : Fin 3 → ℂ) + Pi.single j 1)
      simp only [mulVec_add,mulVec_single_one,star_add,Pi.star_single,star_one,
        add_dotProduct,single_dotProduct,one_mul,Pi.add_apply,Matrix.col_apply,he,hf,
        entries _ _ h] at hq
      have hv := (Complex.nonneg_iff.mp hq).1
      norm_num [h,h.symm] at hv
      linarith
    · have hq := hx.1.dotProduct_mulVec_nonneg
        ((Pi.single i 1 : Fin 3 → ℂ) - Pi.single j 1)
      simp only [mulVec_sub,mulVec_single_one,star_sub,Pi.star_single,star_one,
        sub_dotProduct,single_dotProduct,one_mul,Pi.sub_apply,Matrix.col_apply,he,hf,
        entries _ _ h] at hq
      have hv := (Complex.nonneg_iff.mp hq).1
      norm_num [h,h.symm] at hv
      linarith
  linarith

/-- Section III B. No affine physical right inverse exists, even if
only midpoints of admissible data are required to be preserved. -/
public theorem no_affine {E : Fin (3+1) → Fin 3 → T} (he : FastSimple19.Mutual E)
    (a : Fin (3+1)) (ha : ∀ i, E a i = single i i 1) (F : T → T) :
    let P := projection E (univ.erase a)
    (∀ X, physical X → physical (F (P X)) ∧ P (F (P X)) = P X) →
    (∀ X Y, physical X → physical Y →
      F ((1/2:ℝ) • (P X + P Y)) = (1/2:ℝ) • (F (P X) + F (P Y))) → False := by
  intro P hc hf
  let U := (3:ℂ)⁻¹ • (1:T)
  have ho (X : T) (hx : physical X) (i j : Fin 3) :
      P X i j = if i=j then (3:ℂ)⁻¹ else X i j := by
    simpa using omit_one he (by decide) a ha X hx.2 i j
  have hu : physical U := by
    have h : U = ((3:ℝ)⁻¹) • (1:T) := by ext;simp [U,Complex.real_smul]
    refine ⟨h.symm ▸ ((Matrix.PosSemidef.one : (1:T).PosSemidef).smul (by norm_num : (0:ℝ) ≤ 3⁻¹)),?_⟩
    norm_num [U]
  have heq : P U = U := by
    ext i j
    rw [ho U hu]
    by_cases h : i=j <;> simp [U,h]
  have hdiag (i j k : Fin 3) (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j) :
      (F U k k).re = 0 := by
    have hzero (b : Bool) : (F (P (pair i j b)) k k).re = 0 := by
      have hs := state i j h b
      obtain ⟨hp,hg⟩ := hc _ hs
      have hx (s t : Fin 3) (hst : s ≠ t) :
          F (P (pair i j b)) s t = pair i j b s t := by
        have hl := congrArg (fun Z : T => Z s t) hg
        simpa only [ho _ hp,ho _ hs,ite_eq_right hst] using hl
      exact support i j k h hi hj b _ hp (hx i j h) (hx j i h.symm)
    have hp := state i j h true
    have hn := state i j h false
    have hmid : (1/2:ℝ) • (P (pair i j true) + P (pair i j false)) = U := by
      ext s t
      simp only [Matrix.smul_apply,Matrix.add_apply,ho _ hp,ho _ hn,entries _ _ h,U,
        Matrix.one_apply,Complex.real_smul,smul_eq_mul]
      split_ifs <;> norm_num; contradiction
    rw [← hmid,hf _ _ hp hn,Matrix.smul_apply,Matrix.add_apply,Complex.smul_re,Complex.add_re,
      hzero,hzero,add_zero,smul_zero]
  have ht := (hc U hu).1.2
  rw [heq,Matrix.trace,Fin.sum_univ_three] at ht
  have hr := congrArg Complex.re ht
  simp only [Matrix.diag_apply,Complex.add_re,Complex.one_re] at hr
  rw [hdiag 1 2 0 (by decide) (by decide) (by decide),hdiag 0 2 1 (by decide) (by decide)
    (by decide),hdiag 0 1 2 (by decide) (by decide) (by decide)] at hr
  norm_num at hr

end
end QatlibQuantumMeasurement.Papers.LeastBiasQST15
