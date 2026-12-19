module

public import QatlibQuantumMeasurement.Papers.CSQST10.Bernstein
public import QatlibQuantumMeasurement.Papers.CVCompSens11.CVCompressedSensing

/-!
# The two imperfect-frame deviation estimates

Lemmas 4 and 5 of arXiv:1111.0853v1. The one-draw bounds (28)–(32)
are inputs. The proof uses the finite matrix Bernstein result on actual
iid records and accounts for the deterministic conditioning bias.
-/

open Matrix Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open scoped Matrix.Norms.L2Operator Classical

namespace QatlibQuantumMeasurement.Papers.CVCompSens11

variable {d m : ℕ} [NeZero d] {α : Type} [Fintype α]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

private lemma shifted_tail (p : FinDist α) (X : α → M) (B : M)
    (hx : ∀ a, (X a).IsHermitian) (hz : ∑ i, p.prob i • X i = 0)
    (hm : 0 < m) {t V : ℝ} (ht : 0 < t) (hv : 0 < V)
    (hB : ‖B‖ ≤ t/2) (hV : ‖finiteMatrixSecond p X‖ ≤ V)
    (hR : ∀ i, t/2 * ‖X i‖ ≤ 2 * m * V) :
    p.probEvent (fun z : Fin m → α => t < ‖(∑ j, X (z j)) + B‖) ≤
      2*d * Real.exp (-((t/2)^2)/(4*m*V)) := by
  refine le_trans ?_ (CSQST10.variance_bernstein_eq9 p X hx hz m hm (t/2)
    (by positivity) V hv hV hR)
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro z hz'
    simp only [mem_filter,mem_univ,true_and] at hz' ⊢
    linarith [norm_add_le (∑ j, X (z j)) B]
  · intro z _ _
    exact prod_nonneg fun i _ => p.nonneg (z i)

/-- Equation (30) for any finite projected design obeying the given
one-draw bounds, with projected dimension d ≤ 2nr. -/
public theorem tangent_tail (p : FinDist α) (X : α → M) (B : M)
    (hx : ∀ a, (X a).IsHermitian) (hz : ∑ i, p.prob i • X i = 0)
    (hm : 0 < m) {n r κ ν t : ℝ} (hr : 0 < r) (hk : 0 < κ) (hv : 0 < ν)
    (hd : d ≤ 2*n*r) (hl : 1/(4*Real.sqrt r) ≤ t) (ht : t ≤ 4)
    (hB : ‖B‖ ≤ 1/(8*Real.sqrt r))
    (hV : ‖finiteMatrixSecond p X‖ ≤ 4*ν/(m*κ)) (hR : ∀ i, ‖X i‖ ≤ 2*ν/κ) :
    p.probEvent (fun z : Fin m → α => t < ‖(∑ j, X (z j)) + B‖) ≤
      4*n*r * Real.exp (-(t^2*κ)/(64*ν)) := by
  have hp : 0<t := lt_of_lt_of_le (by positivity) hl
  have hb : ‖B‖ ≤ t/2 := by
    have he : 1/(4*Real.sqrt r) = 2*(1/(8*Real.sqrt r)) := by ring
    linarith
  have hu i : t/2 * ‖X i‖ ≤ 2*m*(4*ν/(m*κ)) := by
    refine (mul_le_mul (by linarith : t/2 ≤ 2) (hR i) (norm_nonneg _) (by norm_num)).trans ?_
    field_simp
    norm_num
  have he : -((t/2)^2)/(4*m*(4*ν/(m*κ))) = -(t^2*κ)/(64*ν) := by
    field_simp
    ring
  refine le_trans (shifted_tail p X B hx hz hm hp (by positivity) hb hV hu) ?_
  rw [he]
  exact mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le

/-- Equation (33) on unit-norm input as in the proof. The random
operator here is the centered off-tangent sum plus its bias (31). -/
public theorem orthogonal_tail (p : FinDist α) (X : α → M) (B : M)
    (hx : ∀ a, (X a).IsHermitian) (hz : ∑ i, p.prob i • X i = 0)
    (hm : 0 < m) {r κ ν t : ℝ} (hr : 0 < r) (hk : 0 < κ) (hv : 0 < ν)
    (hl : 1/(2*Real.sqrt r) ≤ t) (ht : t ≤ 2*Real.sqrt (2/r))
    (hB : ‖B‖ ≤ 1/(8*Real.sqrt r))
    (hV : ‖finiteMatrixSecond p X‖ ≤ 2*ν/(m*κ*r))
    (hR : ∀ i, ‖X i‖ ≤ 2*Real.sqrt 2*ν/(Real.sqrt r*κ)) :
    p.probEvent (fun z : Fin m → α => t < ‖(∑ j, X (z j)) + B‖) ≤
      2*d * Real.exp (-(t^2*κ*r)/(32*ν)) := by
  have hp : 0<t := lt_of_lt_of_le (by positivity) hl
  have hb : ‖B‖ ≤ t/2 := by
    have he : 1/(2*Real.sqrt r) = 4*(1/(8*Real.sqrt r)) := by ring
    linarith [norm_nonneg B]
  have hu i : t/2 * ‖X i‖ ≤ 2*m*(2*ν/(m*κ*r)) := by
    refine (mul_le_mul (by linarith : t/2 ≤ Real.sqrt (2/r)) (hR i)
      (norm_nonneg _) (by positivity)).trans_eq ?_
    rw [Real.sqrt_div (by norm_num)]
    field_simp
    norm_num [Real.sq_sqrt hr.le, mul_comm]
  have he : -((t/2)^2)/(4*m*(2*ν/(m*κ*r))) = -(t^2*κ*r)/(32*ν) := by
    field_simp
    ring
  rw [← he]
  exact shifted_tail p X B hx hz hm hp (by positivity) hb hV hu

end QatlibQuantumMeasurement.Papers.CVCompSens11
