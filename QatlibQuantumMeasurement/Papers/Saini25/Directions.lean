module

public import QatlibQuantumMeasurement.Papers.Saini25.Metric
import Mathlib.Tactic.LinearCombination

/-! ## Best and worst encoding directions, (14)–(19)

Work in the orthonormal eigenbasis of the mean-zero subspace from the
spectral theorem. Multiplicities of both endpoint eigenvalues are allowed.
-/

@[expose] public section
open Matrix Complex
namespace QatlibQuantumMeasurement.Papers.Saini25
noncomputable section
variable {d : ℕ} {K J : Type*} [Fintype J] [Fintype K] [DecidableEq K]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

omit [DecidableEq K] in
private theorem linear_left (ρ Y : M) (B : K → M) (c : K → ℝ) :
    metric ρ (∑ i, c i • B i) Y = ∑ i, c i * metric ρ (B i) Y := by
  simp [metric,Matrix.mul_sum,Finset.sum_mul,trace_sum,re_sum,Complex.real_smul]

omit [DecidableEq K] in
private theorem linear_right (ρ X : M) (B : K → M) (c : K → ℝ) :
    metric ρ X (∑ i, c i • B i) = ∑ i, c i * metric ρ X (B i) := by
  simp [metric,Matrix.mul_sum,trace_sum,re_sum,Complex.real_smul]

omit [DecidableEq K] in
private theorem action (ρ : M) (E : J → M) (B : K → M) (c : K → ℝ) :
    frame ρ E (∑ i, c i • B i) = ∑ i, c i • frame ρ E (B i) := by
  simp only [frame,linear_left, Finset.sum_div,Finset.sum_smul,Finset.smul_sum,
    smul_smul,mul_div_assoc]
  rw [Finset.sum_comm]

/-- Bounds and both equality criteria in Theorem 1. The ordered
endpoints on the centered subspace are the smallest and the second
largest eigenvalues on the full space by Proposition 1. -/
theorem directions (ρ : M) (E : J → M) (B : K → M)
    (ho : ∀ i j, metric ρ (B i) (B j) = if i=j then 1 else 0)
    (v : K → ℝ) (he : ∀ i, frame ρ E (B i) = v i • B i)
    (a b : K) (hb : ∀ i, v a ≤ v i ∧ v i ≤ v b)
    (X : M) (c : K → ℝ) (hx : X = ∑ i, c i • B i) (hq : 0 < metric ρ X X) :
    let R := fisher ρ E X X / metric ρ X X
    v a ≤ R ∧ R ≤ v b ∧
    (R = v a ↔ frame ρ E X = v a • X) ∧ (R = v b ↔ frame ρ E X = v b • X) := by
  intro R
  have hu (i) : metric ρ X (B i) = c i := by
    rw [hx,linear_left]
    simp [ho]
  have hn : metric ρ X X = ∑ i, c i ^ 2 := by
    conv_lhs => arg 3; rw [hx]
    rw [linear_right]
    simp only [hu,sq]
  have hf : fisher ρ E X X = ∑ i, (c i)^2 * v i := by
    rw [← (pairing ρ E X X).1]
    conv_lhs => arg 3; rw [hx,action]
    simp_rw [he,smul_smul]
    rw [linear_right]
    exact Finset.sum_congr rfl fun i _ => by rw [hu];ring
  have eq (r : ℝ) (p : ∀ i, (c i)^2*(v i-r) = 0) : frame ρ E X = r • X := by
    rw [hx,action,Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [he i,smul_smul,smul_smul]
    rcases mul_eq_zero.mp (p i) with h|h
    · rw [sq_eq_zero_iff.mp h,zero_mul,mul_zero]
    · rw [sub_eq_zero.mp h,mul_comm]
  have rv (r : ℝ) (h : frame ρ E X = r • X) : R = r := by
    unfold R
    rw [div_eq_iff hq.ne',← (pairing ρ E X X).1,h]
    simp [metric,Complex.real_smul]
  have low (i) (_ : i ∈ Finset.univ) : 0 ≤ (c i)^2*(v i-v a) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hb i).1)
  have high (i) (_ : i ∈ Finset.univ) : 0 ≤ (c i)^2*(v b-v i) :=
    mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (hb i).2)
  have hl : (∑ i, (c i)^2*(v i-v a)) = fisher ρ E X X - v a * metric ρ X X := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hf,hn]
    ring
  have hh : (∑ i, (c i)^2*(v b-v i)) = v b * metric ρ X X - fisher ρ E X X := by
    simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hf,hn]
    ring
  refine ⟨(le_div_iff₀ hq).mpr (sub_nonneg.mp (hl ▸ Finset.sum_nonneg low)),
    (div_le_iff₀ hq).mpr (sub_nonneg.mp (hh ▸ Finset.sum_nonneg high)), ⟨?_,rv _⟩,⟨?_,rv _⟩⟩
  · intro h
    apply eq
    exact fun i => (Finset.sum_eq_zero_iff_of_nonneg low).mp
      (hl.trans (sub_eq_zero.mpr ((div_eq_iff hq.ne').mp h))) i (Finset.mem_univ i)
  · intro h
    apply eq
    have z := (Finset.sum_eq_zero_iff_of_nonneg high).mp
      (hh.trans (sub_eq_zero.mpr ((div_eq_iff hq.ne').mp h).symm))
    intro i
    rw [← neg_sub (v b) (v i),mul_neg,z i (Finset.mem_univ i),neg_zero]

end
end QatlibQuantumMeasurement.Papers.Saini25
