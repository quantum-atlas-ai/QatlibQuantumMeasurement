module

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import QatlibQuantumMeasurement.Papers.TTCrossQST22.PauliReadout
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Copy budget for the RMS target in §III

The estimator is the arithmetic mean of independent signs. Its
variance controls an individual Pauli expectation at the scale of
the RMS of all Pauli expectations. This is not a stability bound
for the reconstructed state.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

section

variable {Ω : Type*} [Fintype Ω]

private theorem centered_square (p x : Ω → ℝ) (v : ℝ)
    (hp : ∑ i, p i = 1) (hx : ∑ i, p i*x i = 0) (hv : ∑ i, p i*(x i)^2 = v)
    (n : ℕ) (t : ℝ) :
    ∑ s : Fin n → Ω, (∏ k, p (s k)) * (t + ∑ k, x (s k))^2 = t^2 + n*v := by
  classical
  induction n generalizing t with
  | zero => simp
  | succ n ih =>
    rw [← Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1) => Ω)) _ _ (fun _ => rfl),
      Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.sum_univ_succ, Fin.cons_zero,
      Fin.cons_succ]
    have step (i : Ω) :
        ∑ s : Fin n → Ω, p i * (∏ k, p (s k)) * (t+(x i + ∑ k, x (s k)))^2 =
        (p i * (t^2+n*v) + (2*t)*(p i*x i)) + p i*(x i)^2 := by
      simp_rw [← add_assoc t (x i), mul_assoc (p i)]
      rw [← Finset.mul_sum, ih]
      ring
    simp only [step, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hp,hx,hv]
    push_cast
    ring

/-- Squared standard-error bound used immediately before (16). -/
public theorem sign_mse (p Z : Ω → ℝ) (hp : ∑ o, p o = 1)
    (hz : ∀ o, Z o ^ 2 = 1) (m : ℕ) (hm : 0 < m) :
    let μ := ∑ o, p o * Z o
    (∑ s : Fin m → Ω, (∏ i, p (s i))*((∑ i, Z (s i))/m - μ)^2) ≤ 1/(m:ℝ) := by
  intro μ
  let x := fun o => Z o - μ
  have hμ : ∑ o, p o*Z o = μ := rfl
  have hx : ∑ o, p o*x o = 0 := by
    simp only [x,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,hp,hμ,one_mul,sub_self]
  have hv : ∑ o, p o*(x o)^2 = 1 - μ^2 := by
    have he (o : Ω) : p o*(x o)^2 = p o - (2*μ)*(p o*Z o) + p o*μ^2 := by
      unfold x
      linear_combination p o * hz o
    simp only [he,Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.sum_mul,hp,hμ]
    ring
  have h := centered_square p x _ hp hx hv m 0
  simp only [zero_add,zero_pow (show 2 ≠ 0 by decide)] at h
  calc
    _ = (∑ s : Fin m → Ω, (∏ i, p (s i))*(∑ i, x (s i))^2) / (m:ℝ)^2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun s _ => ?_
      simp only [x,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
        nsmul_eq_mul]
      field_simp
    _ = (1-μ^2)/(m:ℝ) := by rw [h];field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (sub_le_self _ (sq_nonneg _)) (by positivity)

end

variable {n : ℕ}
local notation "M" => Matrix (IncompLowRank15.Basis n) (IncompLowRank15.Basis n) ℂ

private theorem purity (ρ : M) (h : ρ.PosSemidef) (ht : ρ.trace = 1) :
    1/(2:ℝ)^n ≤ (ρ*ρ).trace.re ∧ (ρ*ρ).trace.re ≤ 1 := by
  let p := h.isHermitian.eigenvalues
  have hp : ∑ i, p i = 1 := by
    have he := congrArg Complex.re (h.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
    simpa [p,re_sum] using he
  have hsq : (ρ*ρ).trace.re = ∑ i, (p i)^2 := by
    let U := h.isHermitian.eigenvectorUnitary
    let D := diagonal (fun i => (p i:ℂ))
    have he : ρ*ρ = (U : M) * (D*D) * (star U : M) := by
      conv_lhs => rw [h.isHermitian.spectral_theorem]
      rw [← map_mul,Unitary.conjStarAlgAut_apply]
      rfl
    rw [he,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,diagonal_mul_diagonal,
      trace_diagonal,re_sum]
    simp [sq]
  rw [hsq]
  constructor
  · have hs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (IncompLowRank15.Basis n)) (fun _ => (1:ℝ)) p
    simp only [one_mul,one_pow,Finset.sum_const,nsmul_eq_mul,mul_one] at hs
    rw [hp,one_pow,Finset.card_univ] at hs
    simp only [IncompLowRank15.Basis,Fintype.card_fun,Fintype.card_fin,Nat.cast_pow,
      Nat.cast_ofNat] at hs
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact hs
  · conv_rhs => rw [← hp]
    refine Finset.sum_le_sum fun i hi => ?_
    have hl : 0 ≤ p i := h.eigenvalues_nonneg i
    have hu := (Finset.single_le_sum (f:=p) (fun j _ => h.eigenvalues_nonneg j) hi).trans hp.le
    nlinarith

/-- Eq. (17). The threshold sits between the two printed exponential
budgets, and suffices for the squared RMS-relative target. -/
public theorem budget (ρ : M) (h : ρ.PosSemidef) (ht : ρ.trace = 1) (ε : ℝ) (hε : 0 < ε) :
    let P := (ρ*ρ).trace.re
    let cost := (2:ℝ)^n / (ε^2*P)
    (2:ℝ)^n/ε^2 ≤ cost ∧ cost ≤ (4:ℝ)^n/ε^2 ∧
      ∀ m : ℕ, cost ≤ m → 1/(m:ℝ) ≤ ε^2*(P/(2:ℝ)^n) := by
  intro P cost
  obtain ⟨hl,hu⟩ := purity ρ h ht
  have hp : 0 < P := lt_of_lt_of_le (by positivity) hl
  have hd : 0 < (2:ℝ)^n := by positivity
  have hc : 0 < cost := by unfold cost; positivity
  refine ⟨?_,?_,?_⟩
  · exact div_le_div_of_nonneg_left hd.le (by positivity) (mul_le_of_le_one_right (by positivity) hu)
  · unfold cost
    rw [show (4:ℝ) = 2*2 by norm_num,mul_pow]
    calc
      _ ≤ (2:ℝ)^n / (ε^2*(1/(2:ℝ)^n)) :=
        div_le_div_of_nonneg_left hd.le (by positivity) (mul_le_mul_of_nonneg_left hl (by positivity))
      _ = _ := by field_simp
  · intro m hm
    have hm' : 0 < (m:ℝ) := hc.trans_le hm
    unfold cost at hm
    field_simp at hm ⊢
    nlinarith

end QatlibQuantumMeasurement.Papers.TTCrossQST22
