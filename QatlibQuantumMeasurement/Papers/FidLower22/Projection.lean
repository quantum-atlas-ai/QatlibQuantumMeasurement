module

public import QatlibQuantumMeasurement.Papers.FidLower22.FidelityLowerBound
public import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.LinearCombination

/-! ## Purification-space projection, Steps 3–5

Both the chosen purification and the final estimate belong to the
projected subspace. This lets us compare the final and original
vectors by a product of squared overlaps.
-/

@[expose] public section
open scoped InnerProductSpace
namespace QatlibQuantumMeasurement.Papers.FidLower22

/-- From a high-overlap purification to the high-survival event and
the final fidelity guarantee on the success branch. -/
theorem projected_tomography {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (P : E →ₗ[ℂ] E) (hp : ∀ x y, ⟪P x,y⟫_ℂ = ⟪x,P y⟫_ℂ) (x y : E)
    (hy : ‖y‖ = 1) (hs : P y = y) {ε : ℝ} (he : 0 ≤ ε) (hl : ε < 1)
    (hf : 1-ε ≤ ‖⟪x,y⟫_ℂ‖^2) :
    let u := ‖P x‖⁻¹ • P x
    1-ε ≤ ‖P x‖^2 ∧ ‖u‖ = 1 ∧
    ∀ z, P z = z → 1-ε ≤ ‖⟪u,z⟫_ℂ‖^2 → 1-16*ε ≤ ‖⟪x,z⟫_ℂ‖^2 := by
  intro u
  have hb : 1-ε ≤ ‖P x‖^2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) (P x) y
    rw [hp,hs,hy,mul_one] at h
    exact hf.trans (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have hn : ‖P x‖ ≠ 0 := by intro h;rw [h] at hb;nlinarith
  refine ⟨hb,by simp [u,norm_smul,hn],?_⟩
  intro z hz h
  have hu : P x = (‖P x‖:ℝ) • u := by
    rw [show u = _ from rfl, smul_smul, mul_inv_cancel₀ hn,one_smul]
  rw [← hz,← hp,hu,← Complex.coe_smul,inner_smul_left,norm_mul,Complex.conj_ofReal,Complex.norm_real,Real.norm_eq_abs,abs_norm,mul_pow]
  have hh := mul_le_mul hb h (by linarith) (sq_nonneg _)
  nlinarith [hh,sq_nonneg ε]

/-- Twice the required number of fresh trials leaves enough projected
copies except on an event of weight at most 2ε. Only the first moment
of the number of rejected trials is needed. -/
theorem enough_copies {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ x, 0 ≤ w x)
    (lost : Ω → ℕ) (m : ℕ) (hm : 0 < m) (ε : ℝ)
    (h : ∑ x, w x * (lost x:ℝ) ≤ 2*m*ε) :
    ∑ x, (if m < lost x then w x else 0) ≤ 2*ε := by
  apply (mul_le_mul_iff_left₀ (show (0:ℝ) < m by exact_mod_cast hm)).mp
  rw [Finset.sum_mul,show (2*ε)*(m:ℝ) = 2*m*ε by ring]
  refine le_trans (Finset.sum_le_sum ?_) h
  intro x _
  split
  next hx => exact mul_le_mul_of_nonneg_left (by exact_mod_cast hx.le) (hw x)
  next => simp [mul_nonneg (hw x)]

/-- The absorption step in §2 for uniform constants on a low-rank range. -/
theorem reduction_cost (c C n r d ε extra : ℝ)
    (hc : 0 < c) (hC : 0 ≤ C) (hr : 0 ≤ r) (hd : 0 ≤ d)
    (hdom : 32*C*r ≤ c*d)
    (hpure : c*(r*d) ≤ (n+extra)*(16*ε)) (hcost : extra*ε ≤ C*r^2) :
    CopyLowerBound (c/32) n r d ε := by
  unfold CopyLowerBound
  have h := reductionSampleArithmetic (c:=c/16) (C:=C) (n:=n) (eps:=ε)
    (by positivity) hC hr hd (by linarith) (by nlinarith)
  linarith

/-- In the range r=d, a quadratic overhead can alone exhaust the
entire pure-state lower bound. This tests the inference, not the bound. -/
theorem subtraction_gap (d : ℝ) (hd : 0 < d) :
    1*d*d ≤ 0*(1/32) + 1*d^2 ∧ ∀ c : ℝ, 0<c → ¬ CopyLowerBound c 0 d d (1/32) := by
  refine ⟨by nlinarith,fun c hc => ?_⟩
  unfold CopyLowerBound
  rw [zero_mul]
  exact not_le.mpr (by positivity)

end QatlibQuantumMeasurement.Papers.FidLower22
