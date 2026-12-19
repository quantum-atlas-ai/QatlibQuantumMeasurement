module

public import QatlibQuantumMeasurement.Papers.ProjectiveIC21.Completeness
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Minimal-outcome and equal-trace reduction of a POVM

Theorem 3 of arXiv:2112.13052v1. For the first step choose an effect
whose coefficient in the identity expansion is nonzero. For the second
step use the completeness of the new effects to recover the identity.
This accounts for the cross terms in Appendix D.
-/

open Matrix Submodule
open scoped ComplexOrder
open Qatlib.Foundations.PureStateMath (Operator)

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21

variable {n : ℕ} [NeZero n] {ι : Type*} [Fintype ι]

/-- Retain a basis and merge all other outcomes into one chosen member.
This gives a complete, positive, minimal IC family. -/
public theorem reduce_outcomes (M : ι → Operator n) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) (hic : Determines M) :
    ∃ (s : Fin (n^2) ↪ ι) (a : Fin (n^2)) (D : Operator n), D.PosSemidef ∧
      D + ∑ i, M (s i) = 1 ∧
      let N := fun i => (if i=a then D else 0) + M (s i)
      (∀ i, (N i).PosSemidef) ∧ (∑ i, N i = 1) ∧ Determines N := by
  classical
  obtain ⟨s,hi⟩ := (rank_criterion M hp hs).2.mp hic
  let X := M ∘ s
  have hb : span ℂ (Set.range X) = ⊤ := hi.span_eq_top_of_card_eq_finrank
    (by simp [Operator,Module.finrank_matrix,pow_two])
  obtain ⟨c,hc⟩ := (mem_span_range_iff_exists_fun ℂ (v:=X) (x:=1)).mp (by rw [hb];trivial)
  obtain ⟨a,ha⟩ : ∃ a, c a ≠ 0 := by
    by_contra! he
    simp [he] at hc
  let D := ∑ i ∈ (Finset.univ.map s)ᶜ, M i
  have hd : D.PosSemidef := posSemidef_sum _ (fun i _ => hp i)
  have ht : D + ∑ i, M (s i) = 1 := by
    rw [← Finset.sum_map,Finset.sum_compl_add_sum,hs]
  refine ⟨s,a,D,hd,ht,?_⟩
  intro N
  have hn (i) : (N i).PosSemidef := by
    unfold N
    split
    · exact hd.add (hp _)
    · rw [zero_add];exact hp _
  have hsum : ∑ i, N i = 1 := by simpa [N,Finset.sum_add_distrib] using ht
  refine ⟨hn,hsum,(determines_iff_span N hn hsum).mpr ?_⟩
  let S := span ℂ (Set.range N)
  have hmem (i) : N i ∈ S := subset_span ⟨i,rfl⟩
  have hI : (1 : Operator n) ∈ S := hsum ▸ S.sum_mem (t:=Finset.univ) (fun i _ => hmem i)
  have hm (i) (h : i ≠ a) : X i ∈ S := by simpa [N,X,h] using hmem i
  apply top_unique
  rw [← hb]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases he : i=a
  · subst i
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hc
    have hv := S.sub_mem hI (S.sum_mem (t:=Finset.univ.erase a)
      (fun j hj => S.smul_mem (c j) (hm j (Finset.mem_erase.mp hj).1)))
    rw [← hc,add_sub_cancel_left] at hv
    simpa [smul_smul,ha] using S.smul_mem (c a)⁻¹ hv
  · exact hm i he

/-- Uniform shift and rescaling in Appendix D. -/
@[expose] public noncomputable def shifted (M : Fin (n^2) → Operator n) (T : ℝ)
    (i : Fin (n^2)) : Operator n :=
  ((n:ℂ)*T)⁻¹ • (M i + (((T:ℂ)-(M i).trace)/n) • (1:Operator n))

/-- The equal-trace construction at the maximum trace preserves all
three POVM properties and injectivity on physical states. -/
public theorem optimize (M : Fin (n^2) → Operator n) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) (hic : Determines M) :
    ∃ a, let T := (M a).trace.re
         (∀ i, (M i).trace.re ≤ T) ∧ 0 < T ∧
         (∀ i, (shifted M T i).PosSemidef ∧ (shifted M T i).trace = (n:ℂ)⁻¹) ∧
         (∑ i, shifted M T i = 1) ∧ Determines (shifted M T) := by
  obtain ⟨a,_,ha⟩ := Finset.exists_max_image Finset.univ (fun i => (M i).trace.re)
    Finset.univ_nonempty
  refine ⟨a,?_⟩
  intro T
  have hmax (i) : (M i).trace.re ≤ T := ha i (Finset.mem_univ i)
  have htr : ∑ i, (M i).trace = (n:ℂ) := by rw [← trace_sum,hs];simp
  have ht : 0 < T := by
    by_contra! h
    have hn := Finset.sum_nonpos (s:=Finset.univ) (fun i _ => le_trans (hmax i) h)
    rw [← Complex.re_sum,htr,Complex.natCast_re] at hn
    exact (by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne n) : 0 < (n:ℝ)).not_ge hn
  have hn : (n:ℂ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have hT : (T:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
  have hz : 0 ≤ (T:ℂ) := by exact_mod_cast ht.le
  have he (i) : (shifted M T i).PosSemidef ∧ (shifted M T i).trace = (n:ℂ)⁻¹ := by
    constructor
    · have hh : (M i).trace ≤ T := by
        obtain ⟨_,hi⟩ := Complex.nonneg_iff.mp (hp i).trace_nonneg
        exact Complex.le_def.mpr ⟨hmax i,hi.symm⟩
      exact ((hp i).add (Matrix.PosSemidef.one.smul
        (div_nonneg (sub_nonneg.mpr hh) (Nat.cast_nonneg _)))).smul
        (inv_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) hz))
    · simp [shifted,trace_smul]
      field_simp
      ring
  have hsum : ∑ i, shifted M T i = 1 := by
    simp only [shifted,← Finset.smul_sum,Finset.sum_add_distrib,hs,← Finset.sum_smul,
      ← Finset.sum_div,Finset.sum_sub_distrib,htr,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
    rw [← one_smul ℂ (1 : Operator n)] at *
    simp only [smul_smul,mul_one,← add_smul]
    have heq : ((n:ℂ)*T)⁻¹ * (1 + ((n:ℂ)^2 * T - n) / n) = 1 := by
      field_simp
      ring
    rw [heq,one_smul]
  refine ⟨hmax,ht,he,hsum,?_⟩
  intro X Y hX hY hm
  apply hic X Y hX hY
  intro i
  have h := hm i
  simp only [shifted,Matrix.smul_mul,add_mul,one_mul,trace_smul,trace_add,hX.2,hY.2,
    smul_eq_mul] at h
  exact add_right_cancel (mul_left_cancel₀ (inv_ne_zero (mul_ne_zero hn hT)) h)

end QatlibQuantumMeasurement.Papers.ProjectiveIC21
