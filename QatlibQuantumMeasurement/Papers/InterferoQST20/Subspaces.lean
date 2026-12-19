module

public import QatlibQuantumMeasurement.Papers.InterferoQST20.Interferogram
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Adjacent interferometers, Eqs. (10)–(21)

The interferogram of each occupied two-dimensional subspace is
normalized by that subspace's mass as in Eq. (19). Its first column
recovers the relative amplitude needed to traverse the chain.
-/

open Complex Matrix

namespace QatlibQuantumMeasurement.Papers.InterferoQST20

variable {n : ℕ}

@[expose] public noncomputable def density (x : Fin (n+1) → ℂ) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℂ :=
  Matrix.of (fun i j => x i * star (x j))

/-- Normalized local density matrix for the adjacent pair of Eq. (11). -/
@[expose] public noncomputable def localDensity (u v : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  let m := u * star u + v * star v
  !![u * star u / m, u * star v / m; v * star u / m, v * star v / m]

/-- One interference pattern for each of d−1 two-dimensional subspaces. -/
@[expose] public noncomputable def patterns (x : Fin (n+1) → ℂ) (k : Fin n) : ℝ → ℂ :=
  fringe (localDensity (x k.castSucc) (x k.succ))

private theorem mass_nonzero {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    u * star u + v * star v ≠ 0 := by
  rw [mul_comm u,mul_comm v,star_def,← normSq_eq_conj_mul_self,
    ← normSq_eq_conj_mul_self,← ofReal_add]
  exact ofReal_ne_zero.mpr (add_pos_of_pos_of_nonneg (normSq_pos.mpr hu) (normSq_nonneg v)).ne'

private theorem local_trace {u : ℂ} (hu : u ≠ 0) (v : ℂ) :
    (localDensity u v).trace = 1 := by
  simp [localDensity,trace,Fin.sum_univ_two,← add_div]
  exact mass_nonzero hu v

private theorem local_ratio {a b c d : ℂ} (ha : a ≠ 0) (hc : c ≠ 0)
    (h : ∀ t, fringe (localDensity a b) t = fringe (localDensity c d) t) :
    b * c = d * a := by
  have he := one_fringe ((local_trace ha b).trans (local_trace hc d).symm) h
  have e := congrFun (congrFun he 0) 0
  have f := congrFun (congrFun he 1) 0
  simp only [localDensity,Matrix.of_apply,Matrix.cons_val_zero,Matrix.cons_val_one] at e f
  have h₁ := mass_nonzero ha b
  have h₂ := mass_nonzero hc d
  rw [div_eq_div_iff h₁ h₂] at e f
  apply mul_right_cancel₀ (mul_ne_zero (show star a ≠ 0 by simpa using ha) h₂)
  linear_combination c * f - d * e

/-- The d−1 normalized interferograms determine the pure state when
the coordinates along the chain are occupied. -/
public theorem qudit_unique {x y : Fin (n+1) → ℂ} (hx : ∀ i, x i ≠ 0)
    (hy : ∀ i, y i ≠ 0) (tx : (density x).trace = 1) (ty : (density y).trace = 1)
    (h : patterns x = patterns y) : density x = density y := by
  have prop (i : Fin (n+1)) : x i * y 0 = y i * x 0 := by
    induction i using Fin.induction with
    | zero => exact mul_comm _ _
    | succ k ih =>
      have he := local_ratio (b := x k.succ) (d := y k.succ) (hx k.castSucc)
        (hy k.castSucc) (congrFun (congrFun h k))
      apply mul_right_cancel₀ (hy k.castSucc)
      linear_combination y 0 * he + y k.succ * ih
  have hp (i j : Fin (n+1)) : density x i j * (y 0 * star (y 0)) =
      density y i j * (x 0 * star (x 0)) := by
    simp only [density,of_apply]
    have e := congrArg star (prop j)
    simp only [star_mul] at e
    linear_combination star (y 0) * star (x j) * prop i + y i * x 0 * e
  have hv : y 0 * star (y 0) = x 0 * star (x 0) := by
    have he := Finset.sum_congr (s₁ := Finset.univ) rfl (fun i _ => hp i i)
    rw [← Finset.sum_mul,← Finset.sum_mul] at he
    change (density x).trace * _ = (density y).trace * _ at he
    simpa [tx,ty] using he
  ext i j
  apply mul_right_cancel₀ (mul_ne_zero (hx 0) (show star (x 0) ≠ 0 by simpa using hx 0))
  simpa only [hv] using hp i j

/-- Two normalized qutrits of opposite relative sign on labels 0 and 2
give identical adjacent interferograms. Both subspace weights are positive. -/
public theorem qutrit_gap :
    ∃ x y : Fin 3 → ℂ, (density x).trace = 1 ∧ (density y).trace = 1 ∧
      density x 0 2 ≠ density y 0 2 ∧ patterns x = patterns y := by
  let r : ℂ := (Real.sqrt 2 : ℂ)/2
  have hr : r * star r = 1/2 := by
    have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
    simp [r]
    linear_combination hs / 4
  rw [star_def] at hr
  refine ⟨![r,0,r],![r,0,-r],?_,?_,?_,?_⟩
  · norm_num [trace,density,Fin.sum_univ_succ,hr]
  · norm_num [trace,density,Fin.sum_univ_succ,hr]
  · norm_num [density,hr]
  · funext k
    fin_cases k <;> simp [patterns,localDensity]

/-- Visibility (22) as the contrast of the fringe in Eq. (18).
The common subspace weight cancels for an occupied pair. -/
public theorem subspace_visibility (ξ θ η φ : ℝ) (hξ : 0 < ξ)
    (hθ : 0 ≤ Real.sin θ) (hη : 0 ≤ Real.cos (η/2)) (t : ℝ) :
    let C := 5 + Real.cos θ * (3 - Real.cos η) + Real.cos η
    let S := 4 * Real.sin θ * Real.cos (η/2)
    let J := fun u => ξ/16 * (C + S * Real.cos (φ-u))
    J (φ + Real.pi) ≤ J t ∧ J t ≤ J φ ∧
      (J φ - J (φ + Real.pi)) / (J φ + J (φ + Real.pi)) = S / C := by
  intro C S J
  have hs : 0 ≤ S := by dsimp [S]; positivity
  have ep : J φ = ξ/16 * (C + S) := by simp [J]
  have em : J (φ+Real.pi) = ξ/16 * (C - S) := by
    simp [J,sub_eq_add_neg]
  rw [ep,em]
  refine ⟨?_,?_,?_⟩
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.neg_one_le_cos (φ-t)]
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    nlinarith [Real.cos_le_one (φ-t)]
  · rw [show ξ/16*(C+S)-ξ/16*(C-S) = ξ/8*S by ring,
        show ξ/16*(C+S)+ξ/16*(C-S) = ξ/8*C by ring]
    exact mul_div_mul_left _ _ (by positivity)

/-- Even for interior angles, Eq. (23) alone does not determine θ.
Both visibilities are 2/3. The phase averages distinguish the angles. -/
public theorem last_visibility :
    ∃ a b : ℝ, 0 < a ∧ a < Real.pi ∧ 0 < b ∧ b < Real.pi ∧
      visibility a 1 = visibility b 1 ∧
      phaseAveragedIntensity a ≠ phaseAveragedIntensity b := by
  have hs : Real.sin (Real.arccos (-(3/5))) = 4/5 := by
    rw [Real.sin_arccos, show 1 - (-(3/5) : ℝ)^2 = (4/5:ℝ)^2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hc := Real.cos_arccos (x := -(3/5)) (by norm_num) (by norm_num)
  refine ⟨Real.pi/2,Real.arccos (-(3/5)),by positivity,by linarith [Real.pi_pos],
    Real.arccos_pos.mpr (by norm_num),Real.arccos_lt_pi.mpr (by norm_num),?_⟩
  norm_num [visibility,phaseAveragedIntensity,hs,hc]

end QatlibQuantumMeasurement.Papers.InterferoQST20
