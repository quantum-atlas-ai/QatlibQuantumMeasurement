module

public import QatlibQuantumMeasurement.Papers.CSQST10.MatrixMoment
public import Qatlib.Concepts.Search.Amplitude.MonteCarloMean.FinDistBounds.FiniteMatrixTail
import Mathlib.Tactic.LinearCombination

/-!
# Matrix Bernstein bound on the full range of (9)

The finite iid record law covers the random Pauli choices of the paper.
We use Qatlib's finite independent trace-exponential bound with the
one-draw estimate (8) at both signs. This keeps the variance and the
uniform radius separate and reaches t = 2mσ²/B.
-/

open Matrix Finset
open Qatlib.Concepts.MonteCarloMean.FinDistBounds
open Qatlib.Concepts.MatrixWeights.WeightsCore
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Classical

namespace QatlibQuantumMeasurement.Papers.CSQST10

variable {d : ℕ} [NeZero d] {α : Type} [Fintype α]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

omit [NeZero d] in
private lemma trace_spectrum (A : M) (ha : A.IsHermitian) (s : ℝ) :
    traceExp (s • A) = ∑ i, Real.exp (s * ha.eigenvalues i) := by
  let H : HermitianMat (Fin d) ℂ := ⟨A,ha⟩
  have h : H.cfc (fun x => Real.exp (s*x)) = (s • H).exp := by
    rw [HermitianMat.exp, ← HermitianMat.cfc_const_mul_id (r := s),
      ← HermitianMat.cfc_comp_apply]
  have ht := H.trace_cfc_eq (fun x => Real.exp (s*x))
  rw [h, HermitianMat.trace_eq_re_trace, mmw_hermitian_exp_mat, HermitianMat.mat_smul] at ht
  exact ht

private lemma threshold (A : M) (ha : A.IsHermitian) {s t : ℝ}
    (hs : 0 ≤ s) (ht : t ≤ ‖A‖) :
    Real.exp (s*t) ≤ traceExp (s • A) + traceExp ((-s) • A) := by
  have h := CStarAlgebra.norm_or_neg_norm_mem_spectrum A ha
  rw [ha.spectrum_real_eq_range_eigenvalues] at h
  rw [trace_spectrum _ ha, trace_spectrum _ ha]
  have ho (a : ℝ) (i : Fin d) : Real.exp (a * ha.eigenvalues i) ≤
      ∑ j, Real.exp (a * ha.eigenvalues j) :=
    single_le_sum (f := fun j => Real.exp (a * ha.eigenvalues j))
      (fun _ _ => (Real.exp_pos _).le) (mem_univ i)
  have hp (a : ℝ) : 0 ≤ ∑ j, Real.exp (a * ha.eigenvalues j) :=
    sum_nonneg fun _ _ => (Real.exp_pos _).le
  refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hs)).trans ?_
  rcases h with ⟨i,hi⟩ | ⟨i,hi⟩
  · exact (by simpa only [hi] using ho s i : Real.exp (s*‖A‖) ≤ _).trans
      (le_add_of_nonneg_right (hp _))
  · exact (by simpa only [hi, neg_mul_neg] using ho (-s) i : Real.exp (s*‖A‖) ≤ _).trans
      (le_add_of_nonneg_left (hp _))

private lemma probability_bound (p : FinDist α) (X : α → M) (hx : ∀ i, (X i).IsHermitian)
    (m : ℕ) (s t : ℝ) (hs : 0 ≤ s) (C : ℝ) (hc : 0 ≤ C)
    (hp : oneDrawMatrixMgf p X s ≤ C • (1 : M))
    (hn : oneDrawMatrixMgf p X (-s) ≤ C • (1 : M)) :
    p.probEvent (fun z : Fin m → α => t ≤ ‖∑ j, X (z j)‖) * Real.exp (s*t) ≤
      2 * d * C^m := by
  have hd := Nat.pos_of_ne_zero (NeZero.ne d)
  rw [show 2 * (d:ℝ) * C^m = d * C^m + d * C^m by ring]
  refine le_trans ?_ (add_le_add (finite_independent_trace_exp_le hd p X hx s C hc hp m)
    (finite_independent_trace_exp_le hd p X hx (-s) C hc hn m))
  rw [FinDist.probEvent, sum_filter, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun z _ => ?_
  let A := ∑ j, X (z j)
  have hA : A.IsHermitian := isSelfAdjoint_sum _ fun j _ => hx (z j)
  have hw : 0 ≤ p.probOf z := prod_nonneg fun i _ => p.nonneg (z i)
  rw [← mul_add]
  split
  · next h => exact mul_le_mul_of_nonneg_left (threshold A hA hs h) hw
  · rw [zero_mul, trace_spectrum _ hA, trace_spectrum _ hA]
    exact mul_nonneg hw (add_nonneg (sum_nonneg fun _ _ => (Real.exp_pos _).le)
      (sum_nonneg fun _ _ => (Real.exp_pos _).le))

/-- Equation (9) with a positive upper bound V for ‖E[X²]‖, as used in
the applications (10) and (16). -/
public theorem variance_bernstein_eq9 (p : FinDist α) (X : α → M)
    (hx : ∀ i, (X i).IsHermitian) (hz : ∑ i, p.prob i • X i = 0)
    (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t)
    (V : ℝ) (hv : 0 < V) (hb : ‖finiteMatrixSecond p X‖ ≤ V)
    (hr : ∀ i, t * ‖X i‖ ≤ 2 * m * V) :
    p.probEvent (fun z : Fin m → α => t ≤ ‖∑ j, X (z j)‖) ≤
      2 * d * Real.exp (-(t^2)/(4 * m * V)) := by
  let s := t / (2 * m * V)
  let C := Real.exp (s^2*V)
  have hs : 0 < s := by unfold s; positivity
  have hr' (i : α) : |s| * ‖X i‖ ≤ 1 := by
    rw [abs_of_pos hs, show s = _ from rfl, div_mul_eq_mul_div]
    exact (div_le_one (by positivity)).mpr (hr i)
  have he : Real.exp (s^2 * ‖finiteMatrixSecond p X‖) • (1:M) ≤ C • (1:M) :=
    smul_le_smul_of_nonneg_right
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hb (sq_nonneg _))) zero_le_one
  have hplus : oneDrawMatrixMgf p X s ≤ C • (1:M) :=
    (scaled_matrix_moment p.prob X s p.nonneg p.sum_one hx hz hr').trans he
  have hminus : oneDrawMatrixMgf p X (-s) ≤ C • (1:M) := by
    have h := scaled_matrix_moment p.prob X (-s) p.nonneg p.sum_one hx hz
      (fun i => by rw [abs_neg]; exact hr' i)
    rw [neg_sq] at h
    exact h.trans he
  have h := probability_bound p X hx m s t hs.le C (Real.exp_pos _).le hplus hminus
  refine (le_div_iff₀ (Real.exp_pos (s*t))).mpr h |>.trans_eq ?_
  rw [show C = _ from rfl, ← Real.exp_nat_mul, mul_div_assoc, ← Real.exp_sub]
  congr 2
  unfold s
  field_simp
  ring

/-- Equation (9), for arbitrary finite iid Hermitian laws with zero mean.
The event here includes equality at the threshold. The hypothesis on
each atom is t‖X‖ ≤ 2mσ². No symmetry of the one-draw law is assumed. -/
public theorem finite_matrix_bernstein_eq9 (p : FinDist α) (X : α → M)
    (hx : ∀ i, (X i).IsHermitian) (hz : ∑ i, p.prob i • X i = 0)
    (m : ℕ) (hm : 0 < m) (t : ℝ) (ht : 0 < t)
    (hv : 0 < ‖finiteMatrixSecond p X‖)
    (hr : ∀ i, t * ‖X i‖ ≤ 2 * m * ‖finiteMatrixSecond p X‖) :
    p.probEvent (fun z : Fin m → α => t ≤ ‖∑ j, X (z j)‖) ≤
      2 * d * Real.exp (-(t^2)/(4 * m * ‖finiteMatrixSecond p X‖)) :=
  variance_bernstein_eq9 p X hx hz m hm t ht _ hv le_rfl hr

end QatlibQuantumMeasurement.Papers.CSQST10
