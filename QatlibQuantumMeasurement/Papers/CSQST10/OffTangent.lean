module

public import QatlibQuantumMeasurement.Papers.CSQST10.Bernstein

/-!
# Concentration of a sample projected off the tangent space

In (15)–(16) the one-draw matrix is (d/m) aᵢ Wᵢ with
aᵢ = tr(wᵢ F) and Wᵢ = P⊥(wᵢ). We use the projected norm bound,
the centered first moment and Parseval in this normalization. The
threshold used in the certificate argument satisfies the radius test.
-/

open Matrix Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

namespace QatlibQuantumMeasurement.Papers.CSQST10

variable {d : ℕ} [NeZero d] {α : Type} [Fintype α]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- The estimate in (15), including the d/m normalization of the
measurement coefficient. F denotes the Hilbert–Schmidt norm of the input. -/
public theorem off_variance_eq15 (p : FinDist α) (W : α → M) (a : α → ℝ)
    (m : ℕ) (F : ℝ) (hw : ∀ i, ‖W i‖ ≤ 1)
    (hparse : ∑ i, p.prob i * a i ^ 2 = F^2 / d) :
    ‖finiteMatrixSecond p (fun i => (d / (m:ℝ) * a i) • W i)‖ ≤ d / (m:ℝ)^2 * F^2 := by
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  unfold finiteMatrixSecond
  calc
    _ ≤ ∑ i, ‖p.prob i • ((d / (m:ℝ) * a i) • W i)^2‖ := norm_sum_le _ _
    _ ≤ ∑ i, (d / (m:ℝ))^2 * (p.prob i * a i^2) := by
      refine sum_le_sum fun i _ => ?_
      rw [norm_smul, Real.norm_of_nonneg (p.nonneg i),
        show (d / (m:ℝ))^2 * (p.prob i * a i^2) = p.prob i * (d / (m:ℝ) * a i)^2 by ring]
      apply mul_le_mul_of_nonneg_left _ (p.nonneg i)
      refine (norm_pow_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      exact mul_le_of_le_one_right (sq_nonneg _) (pow_le_one₀ (norm_nonneg _) (hw i))
    _ = _ := by
      rw [← mul_sum, hparse, div_pow]
      by_cases h : m = 0
      · simp [h]
      field_simp

/-- Probability in (16) for the finite projected frame. This is the
Bernstein regime tR ≤ 2 when |tr(wᵢ F)| ≤ R‖F‖₂. -/
public theorem off_sample_eq16 (p : FinDist α) (W : α → M) (a : α → ℝ)
    (m : ℕ) (hm : 0 < m) (F t R : ℝ) (hF : 0 < F) (ht : 0 < t)
    (hR : t * R ≤ 2) (hw : ∀ i, ‖W i‖ ≤ 1) (hh : ∀ i, (W i).IsHermitian)
    (ha : ∀ i, |a i| ≤ R * F)
    (hz : ∑ i, p.prob i • (a i • W i) = 0)
    (hparse : ∑ i, p.prob i * a i ^ 2 = F^2 / d) :
    p.probEvent (fun z : Fin m → α =>
      t*F ≤ ‖∑ j, (d / (m:ℝ) * a (z j)) • W (z j)‖) ≤
      2 * d * Real.exp (-(t^2) * (m:ℝ)/(4*d)) := by
  let X := fun i => (d / (m:ℝ) * a i) • W i
  let V := d / (m:ℝ)^2 * F^2
  have hd : (0:ℝ) < d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  have hv : 0 < V := by unfold V; positivity
  have hx (i : α) : (X i).IsHermitian := (hh i).smul (by simp [IsSelfAdjoint])
  have h0 : ∑ i, p.prob i • X i = 0 := by
    simp only [X, ← smul_smul]
    simp_rw [smul_comm (p.prob _) (d / (m:ℝ)), ← smul_sum, hz, smul_zero]
  have hr (i : α) : t * F * ‖X i‖ ≤ 2 * m * V := by
    rw [show X i = _ from rfl, norm_smul, Real.norm_eq_abs, abs_mul,
      abs_of_pos (by positivity : (0 : ℝ) < d / (m:ℝ))]
    calc
      _ ≤ t*F*(d / (m:ℝ) * (R*F)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact (mul_le_of_le_one_right (by positivity) (hw i)).trans
          (mul_le_mul_of_nonneg_left (ha i) (by positivity))
      _ = (t*R) * (m*V) := by unfold V; field_simp
      _ ≤ _ := by rw [mul_assoc (2:ℝ)]; exact mul_le_mul_of_nonneg_right hR (by positivity)
  refine (variance_bernstein_eq9 p X hx h0 m hm _ (mul_pos ht hF) V hv
    (off_variance_eq15 p W a m F hw hparse) hr).trans_eq ?_
  congr 2
  unfold V
  field_simp

end QatlibQuantumMeasurement.Papers.CSQST10
