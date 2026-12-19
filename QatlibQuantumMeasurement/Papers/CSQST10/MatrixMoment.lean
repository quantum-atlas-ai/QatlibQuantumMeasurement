module

public import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order

/-!
# Matrix exponential moment in Eq. (8)

Appendix of arXiv:0909.3304v4. The finite distribution need not be
uniform or symmetric. Applying the same bound at both signs of the
Laplace parameter controls the two tails separately.
-/

open Matrix Finset
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

namespace QatlibQuantumMeasurement.Papers.CSQST10

variable {d : ℕ} [NeZero d] {α : Type*} [Fintype α]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

private lemma exp_polynomial (A : M) (ha : IsSelfAdjoint A) (h : ‖A‖ ≤ 1) :
    NormedSpace.exp A ≤ 1 + A + A^2 := by
  have he : cfc Real.exp A ≤ cfc (fun x : ℝ => 1 + x + x^2) A := by
    rw [cfc_le_iff _ _ _ (ha := ha)]
    intro x hx
    exact (exp_bounds_unit_interval ((spectrum.norm_le_norm_of_mem hx).trans h)).2
  rwa [CFC.real_exp_eq_normedSpace_exp ha,
    cfc_add A (fun x : ℝ => 1+x) (fun x => x^2), cfc_const_add 1 (fun x : ℝ => x) A (ha := ha),
    cfc_id' ℝ A ha, cfc_pow_id (R := ℝ) A 2 ha, map_one] at he

omit [NeZero d] in
private lemma exp_upper (A : M) (ha : IsSelfAdjoint A) :
    1 + A ≤ NormedSpace.exp A := by
  have he : cfc (fun x : ℝ => 1 + x) A ≤ cfc Real.exp A := by
    rw [cfc_le_iff _ _ _ (ha := ha)]
    exact fun x _ => by simpa [add_comm] using Real.add_one_le_exp x
  rwa [CFC.real_exp_eq_normedSpace_exp ha, cfc_const_add 1 (fun x : ℝ => x) A (ha := ha),
    cfc_id' ℝ A ha, map_one] at he

/-- The operator inequalities of (8) for centered finite distributions. -/
public theorem exponential_moment_eq8 (p : α → ℝ) (Y : α → M)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hy : ∀ i, IsSelfAdjoint (Y i)) (hn : ∀ i, ‖Y i‖ ≤ 1)
    (hz : ∑ i, p i • Y i = 0) :
    let V := ∑ i, p i • (Y i)^2
    let F := ∑ i, p i • NormedSpace.exp (Y i)
    0 ≤ F ∧ F ≤ 1 + V ∧ 1 + V ≤ NormedSpace.exp V ∧
      F ≤ Real.exp ‖V‖ • (1 : M) := by
  intro V F
  have hv : 0 ≤ V := sum_nonneg fun i _ => smul_nonneg (hp i) (hy i).sq_nonneg
  have hs : IsSelfAdjoint V := (Matrix.nonneg_iff_posSemidef.mp hv).isHermitian
  have hf : F ≤ 1+V := by
    calc
      F ≤ ∑ i, p i • (1 + Y i + (Y i)^2) :=
        sum_le_sum fun i _ => smul_le_smul_of_nonneg_left
          (exp_polynomial (Y i) (hy i) (hn i)) (hp i)
      _ = 1 + V := by
        simp only [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hm, hz, one_smul,
          add_zero, V]
  refine ⟨sum_nonneg fun i _ => smul_nonneg (hp i) (hy i).exp_nonneg,
    hf, exp_upper _ hs, hf.trans ?_⟩
  have hv' : V ≤ ‖V‖ • (1:M) := by
    simpa only [Algebra.algebraMap_eq_smul_one] using IsSelfAdjoint.le_algebraMap_norm_self V hs
  calc
    _ ≤ 1 + ‖V‖ • (1:M) := add_le_add_right hv' 1
    _ = (‖V‖ + 1) • (1:M) := by rw [add_smul, one_smul, add_comm]
    _ ≤ _ := smul_le_smul_of_nonneg_right (Real.add_one_le_exp _) zero_le_one

/-- Substituting Y=λX in (8), valid also for negative λ. -/
public theorem scaled_matrix_moment (p : α → ℝ) (X : α → M) (t : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hm : ∑ i, p i = 1)
    (hx : ∀ i, IsSelfAdjoint (X i)) (hz : ∑ i, p i • X i = 0)
    (hb : ∀ i, |t| * ‖X i‖ ≤ 1) :
    (∑ i, p i • NormedSpace.exp (t • X i)) ≤
      Real.exp (t^2 * ‖∑ i, p i • X i ^ 2‖) • (1 : M) := by
  have hn (i : α) : ‖t • X i‖ ≤ 1 := by rw [norm_smul, Real.norm_eq_abs]; exact hb i
  have hs (i : α) : IsSelfAdjoint (t • X i) := IsSelfAdjoint.smul (by simp [IsSelfAdjoint]) (hx i)
  have he : ∑ i, p i • (t • X i) = 0 := by
    simp_rw [smul_comm (p _) t, ← smul_sum, hz, smul_zero]
  have hmom := (exponential_moment_eq8 p (fun i => t • X i) hp hm hs hn he).2.2.2
  have hv : ∑ i, p i • (t • X i)^2 = t^2 • ∑ i, p i • X i^2 := by
    rw [smul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_pow, smul_comm]
  rwa [hv, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg t)] at hmom

end QatlibQuantumMeasurement.Papers.CSQST10
