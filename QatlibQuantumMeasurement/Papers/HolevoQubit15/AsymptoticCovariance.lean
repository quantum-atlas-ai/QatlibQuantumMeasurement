module

public import QatlibQuantumMeasurement.Papers.HolevoQubit15.HolevoBound
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases

/-!
# Equation (67)

X n is the covariance multiplied by the sample size. We use the
weighted scalar lower bounds and attainability at trace weight as
inputs. The matrix comparison is for an existing limit. Matrix
convergence of an attaining sequence follows without assuming a
covariance limit for that sequence.
-/

open Filter Matrix Topology

namespace QatlibQuantumMeasurement.Papers.HolevoQubit15

local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

/-- The scalar asymptotic bounds at all strictly positive weights. -/
public def weightedLower (X : ℕ → M) (S : M) : Prop :=
  ∀ W, IsWeightMatrix W → ∀ ε : ℝ, 0 < ε →
    ∀ᶠ n in atTop, trMul W S - ε ≤ trMul W (X n)

private theorem test_pos (A : M) (hs : A.IsHermitian)
    (h : ∀ W, IsWeightMatrix W → 0 ≤ trMul W A) : A.PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg hs
  intro v
  let W (t : ℝ) : M := !![v 0^2+t, v 0*v 1; v 0*v 1, v 1^2+t]
  have hp (t : ℝ) (ht : 0 < t) : IsWeightMatrix (W t) := by
    simp [IsWeightMatrix,W]
    refine ⟨by positivity, ?_⟩
    nlinarith [mul_pos (show 0 < v 0^2 + v 1^2 + t by positivity) ht]
  have hc : Continuous (fun t => trMul (W t) A) := by
    simp [trMul,W]
    fun_prop
  have hz : 0 ≤ trMul (W 0) A :=
    ge_of_tendsto (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0))
      (eventually_nhdsWithin_of_forall fun t ht => h _ (hp t ht))
  convert hz using 1
  simp [dotProduct, Fin.sum_univ_two, mulVec, trMul,W]
  ring

/-- First part of Eq. (67). Scalar inequalities for strictly positive
weights imply the Loewner bound for each limiting covariance. -/
public theorem scaled_covariance_lower (X : ℕ → M) (S L : M) (hlo : weightedLower X S)
    (hs : S.IsHermitian) (hl : L.IsHermitian)
    (ht : ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (L i j))) :
    (L-S).PosSemidef := by
  apply test_pos _ (hl.sub hs)
  intro W hw
  have hlim : Tendsto (fun n => trMul W (X n)) atTop (𝓝 (trMul W L)) :=
    ((((ht 0 0).const_mul _).add ((ht 1 0).const_mul _)).add
      ((ht 0 1).const_mul _)).add ((ht 1 1).const_mul _)
  have hm : trMul W S ≤ trMul W L := by
    by_contra! h
    have hh := ge_of_tendsto hlim (hlo W hw ((trMul W S - trMul W L)/2) (by linarith))
    linarith
  rw [show trMul W (L - S) = trMul W L - trMul W S by simp [trMul];ring]
  exact sub_nonneg.mpr hm

private theorem squeeze_entry (X : ℕ → M) (S : M) (Y Z : M) (i j : Fin 2)
    (hs : S 0 1 = S 1 0) (hx : ∀ n, X n 0 1 = X n 1 0)
    (hy : IsWeightMatrix Y) (hz : IsWeightMatrix Z)
    (high : ∀ A : M, A 0 1 = A 1 0 → trMul Y A = 2*tr2 A + A i j)
    (low : ∀ A : M, A 0 1 = A 1 0 → trMul Z A = 2*tr2 A - A i j)
    (hlo : weightedLower X S) (ht : Tendsto (fun n => tr2 (X n)) atTop (𝓝 (tr2 S))) :
    Tendsto (fun n => X n i j) atTop (𝓝 (S i j)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  filter_upwards [hlo Y hy (ε/3) (by positivity), hlo Z hz (ε/3) (by positivity),
    ht.eventually (gt_mem_nhds (show tr2 S < tr2 S + ε/4 by linarith))] with n h₁ h₂ h₃
  rw [high _ hs, high _ (hx n)] at h₁
  rw [low _ hs, low _ (hx n)] at h₂
  change tr2 (X n) < _ at h₃
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith

/-- Second part of (67). A sequence attaining the SLD trace bound
attains all entries at once. Only six positive perturbations of 2I
are needed in the scalar lower-bound hypothesis. -/
public theorem trace_attainment (X : ℕ → M) (S : M) (hs : S 0 1 = S 1 0)
    (hx : ∀ n, X n 0 1 = X n 1 0) (hlo : weightedLower X S)
    (ht : Tendsto (fun n => tr2 (X n)) atTop (𝓝 (tr2 S))) :
    ∀ i j, Tendsto (fun n => X n i j) atTop (𝓝 (S i j)) := by
  intro i j
  fin_cases i <;> fin_cases j
  · refine squeeze_entry X S !![3,0;0,2] !![1,0;0,2] _ _ hs hx ?_ ?_ ?_ ?_ hlo ht
    all_goals norm_num [IsWeightMatrix, trMul, tr2]
    all_goals intros;ring
  · refine squeeze_entry X S !![2,1/2;1/2,2] !![2,-1/2;-1/2,2] _ _ hs hx ?_ ?_ ?_ ?_ hlo ht
    all_goals norm_num [IsWeightMatrix, trMul, tr2]
    all_goals intro A ha;rw [ha];ring
  · refine squeeze_entry X S !![2,1/2;1/2,2] !![2,-1/2;-1/2,2] _ _ hs hx ?_ ?_ ?_ ?_ hlo ht
    all_goals norm_num [IsWeightMatrix, trMul, tr2]
    all_goals intro A ha;rw [ha];ring
  · refine squeeze_entry X S !![2,0;0,3] !![2,0;0,1] _ _ hs hx ?_ ?_ ?_ ?_ hlo ht
    all_goals norm_num [IsWeightMatrix, trMul, tr2]
    all_goals intros;ring

end QatlibQuantumMeasurement.Papers.HolevoQubit15
