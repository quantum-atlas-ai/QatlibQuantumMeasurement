module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Derivatives for a linear Fisher design

Section III of arXiv:0911.4310v1. The coefficient G of a setting is its
Fisher block Aᵀ (∂Λ) P⁻¹ A in Eq. (24). Varying that setting by t adds
tG to F. We differentiate the trace of the inverse and then a component
of the gradient. Equation (28) needs the inverse in both outer terms.
-/

open Matrix
open scoped Matrix.Norms.Operator

namespace QatlibQuantumMeasurement.Papers.Nunn09

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℝ

private lemma derivative_inverse (F G : M) (h : IsUnit F.det) :
    HasDerivAt (fun t : ℝ => (F + t • G)⁻¹) (-(F⁻¹ * G * F⁻¹)) 0 := by
  have hh : HasDerivAt (fun t : ℝ => F + t • G) G 0 := by
    simpa only [one_smul] using! ((hasDerivAt_id' (0 : ℝ)).smul_const G).const_add F
  obtain ⟨u,hu⟩ := F.isUnit_iff_isUnit_det.mpr h
  have hf := hasFDerivAt_ringInverse (𝕜 := ℝ) u
  rw [hu] at hf
  have he : (fun t : ℝ => F + t • G) 0 = F := by simp
  have hf' := hf
  rw [← he] at hf'
  have hc := hf'.comp_hasDerivAt (0 : ℝ) hh
  simpa only [Function.comp_def, _root_.neg_apply, ContinuousLinearMap.mulLeftRight_apply,
    Matrix.coe_units_inv, hu, ← Matrix.nonsing_inv_eq_ringInverse] using! hc

omit [DecidableEq ι] in
private lemma derivative_trace {f : ℝ → M} {G : M} (h : HasDerivAt f G 0) :
    HasDerivAt (fun t => (f t).trace) G.trace 0 := by
  let L := (Matrix.traceLinearMap ι ℝ ℝ).toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt 0 h

/-- The gradient coordinate in (26), written using its setting block G. -/
public noncomputable def designGradient (F G : M) (η : ℝ) : ℝ :=
  η - (G * (F⁻¹ * F⁻¹)).trace

/-- Equation (26). The other settings and the Lagrange multiplier are
held fixed when differentiating. -/
public theorem design_gradient_eq26 (F G : M) (η c : ℝ) (h : IsUnit F.det) :
    HasDerivAt (fun t : ℝ => ((F + t • G)⁻¹).trace + η * (c + t)) (designGradient F G η) 0 := by
  have ht := derivative_trace (derivative_inverse F G h)
  have hl : HasDerivAt (fun t : ℝ => η * (c + t)) η 0 := by
    simpa using! ((hasDerivAt_id' (0 : ℝ)).const_add c).const_mul η
  have hh := ht.add hl
  rw [trace_neg, Matrix.mul_assoc, Matrix.trace_mul_comm F⁻¹, Matrix.mul_assoc, neg_add_eq_sub] at hh
  exact hh

/-- Derivative of the gradient in (26). This identifies the corrected
anticommutator in (27)–(28) for arbitrary pairs of setting blocks. -/
public theorem design_hessian_corrected (F G H : M) (η : ℝ) (h : IsUnit F.det) :
    let V := F⁻¹ * H * F⁻¹
    HasDerivAt (fun t : ℝ => designGradient (F + t • H) G η)
      (G * (F⁻¹ * V + V * F⁻¹)).trace 0 := by
  intro V
  have hi := derivative_inverse F H h
  have hh := (derivative_trace ((hi.fun_mul hi).const_mul G)).const_sub η
  simp only [zero_smul, add_zero, Matrix.neg_mul, Matrix.mul_neg, ← neg_add, trace_neg, neg_neg] at hh
  rw [add_comm (F⁻¹ * V)]
  exact hh

omit [DecidableEq ι] in
/-- Taking the outcome block trace recovers the diagonal entry in (26).
Here W is the inverse probability diagonal, and the selected settings
diagonal is ∂γΛ in (24)–(25). -/
public theorem setting_trace_eq26 {α γ : Type*} [Fintype α] [Fintype γ]
    [DecidableEq α] [DecidableEq γ]
    (A : Matrix (α × γ) ι ℝ) (W : Matrix (α × γ) (α × γ) ℝ) (g : γ) (X : M) :
    let S := diagonal (fun i : α × γ => if i.2 = g then (1 : ℝ) else 0)
    ((Aᵀ * S * W * A) * X).trace = ∑ a, (W * A * X * Aᵀ) (a,g) (a,g) := by
  intro S
  have he : ((Aᵀ * S * W * A) * X).trace = (S * (W * A * X * Aᵀ)).trace := by
    simp only [Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm Aᵀ]
    simp only [Matrix.mul_assoc]
  rw [he]
  simp [S, Matrix.trace, Fintype.sum_prod_type, ite_mul]

/-- Eq. (28) as printed fails on a symmetric Pauli design. In normalized
Pauli coordinates each setting contributes twice a coordinate projector.
The equal design has F = (2/3)I. Its first diagonal Hessian entry is 27,
whereas the anticommutator with F gives 12. -/
public theorem erratum_e002_hessian :
    let F := (2/3 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ)
    let G := diagonal ![(2:ℝ),0,0]
    let V := F⁻¹ * G * F⁻¹
    HasDerivAt (fun t : ℝ => designGradient (F + t • G) G 0) 27 0 ∧
      (G * (F * V + V * F)).trace = 12 ∧ (27 : ℝ) ≠ 12 := by
  intro F G V
  have hi : IsUnit F.det := by norm_num [F, Matrix.det_smul, isUnit_iff_ne_zero]
  have hf : F⁻¹ = (3/2 : ℝ) • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
    apply Matrix.inv_eq_right_inv
    rw [show F = _ from rfl, Matrix.smul_mul, Matrix.one_mul, smul_smul]
    norm_num
  have hg : G * G = (2:ℝ) • G := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [G, Matrix.diagonal_mul, Matrix.diagonal_apply]
  have htr : G.trace = 2 := by norm_num [G, Matrix.trace_diagonal, Fin.sum_univ_succ]
  have ht (x : ℝ) : (G * (x • (1 : Matrix (Fin 3) (Fin 3) ℝ) * V + V * (x • 1))).trace =
      x * 18 := by
    simp only [V, hf, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      Matrix.mul_add, hg, Matrix.trace_add, Matrix.trace_smul, htr, smul_eq_mul]
    ring
  refine ⟨?_, by rw [show F = _ from rfl, ht]; norm_num,
    by norm_num⟩
  have h := design_hessian_corrected F G G 0 hi
  have hv : (G * (F⁻¹ * V + V * F⁻¹)).trace = 27 := by rw [hf, ht]; norm_num
  exact hv ▸ h

end QatlibQuantumMeasurement.Papers.Nunn09
