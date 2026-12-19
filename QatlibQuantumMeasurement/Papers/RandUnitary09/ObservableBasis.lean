module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.OrbitMinor
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Analytic.Linear
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# A basis in which a fixed observable has no zero entries

For each entry separately, permute an eigenbasis and, off the diagonal,
mix two eigenvectors with distinct eigenvalues. The analytic test then
supplies one simultaneous basis almost surely. The observable is fixed
before the basis is sampled.
-/

open Matrix MeasureTheory MeasureTheory.Measure Complex
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "C" => Unitary.conjStarAlgAut ℂ M

private noncomputable def permU (σ : Equiv.Perm (Fin d)) : G :=
  ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul, inv_mul_cancel,
      permMatrix_one])⟩

private lemma perm_entry (σ : Equiv.Perm (Fin d)) (O : M) (i j : Fin d) :
    C (permU σ) O i j = O (σ i) (σ j) := by
  rw [Unitary.conjStarAlgAut_apply, permU, star_eq_conjTranspose]
  simp only [conjTranspose_permMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv, submatrix_apply, id_eq, Equiv.Perm.inv_def,
    Equiv.symm_symm]

private lemma send_pair {i j a b : Fin d} (hij : i ≠ j) (hab : a ≠ b) :
    ∃ σ : Equiv.Perm (Fin d), σ i = a ∧ σ j = b := by
  let τ := Equiv.swap i a
  have hi : τ i = a := Equiv.swap_apply_left _ _
  have hj : a ≠ τ j := fun h => hij (τ.injective (hi.trans h))
  exact ⟨τ.trans (Equiv.swap (τ j) b), by
    rw [Equiv.trans_apply, hi, Equiv.swap_apply_of_ne_of_ne hj hab],
    Equiv.swap_apply_left _ _⟩

private lemma mixed_pair {x : Fin d → ℂ} {a b : Fin d} (h : x a ≠ x b) :
    ∃ u : G, C u (diagonal x) a b ≠ 0 := by
  have hab : a ≠ b := fun h' => h (congrArg x h')
  let P : M := (Equiv.swap a b).permMatrix ℂ
  have hp : star P = P := by simp [P, star_eq_conjTranspose, Equiv.Perm.inv_def]
  have hp2 : P * P = 1 := by
    have hu : star P * P = 1 := (permU (Equiv.swap a b)).property.1
    rwa [hp] at hu
  have hpab : P a b = 1 := by simp [P, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply]
  let s : ℂ := (Real.sqrt 2 : ℂ) / 2
  have hs : star s = s := by simp [s]
  have hsq : s*s = 1/2 := by
    have ht : (Real.sqrt 2 : ℂ)^2 = 2 := by exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    unfold s
    linear_combination ht/4
  let R : M := s • (1 + I • P)
  have hR : star R = s • (1 + (-I) • P) := by
    rw [show R = _ from rfl, star_smul, hs, star_add, star_one, star_smul, hp,
      show star I = -I from Complex.conj_I]
  have hu : R ∈ unitary M := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    rw [hR, show R = _ from rfl, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hsq,
      Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add, Matrix.mul_one,
      Matrix.mul_smul, hp2, smul_add I, smul_smul I (-I), mul_neg, I_mul_I, neg_neg, one_smul,
      neg_smul, add_assoc, ← add_assoc (-(I • P)), neg_add_cancel, zero_add,
      ← two_smul ℂ, smul_smul]
    norm_num
  refine ⟨⟨R,hu⟩,?_⟩
  change (R * diagonal x * star R) a b ≠ 0
  have hzero : (P * diagonal x * P) a b = 0 := by
    have h' := perm_entry (Equiv.swap a b) (diagonal x) a b
    change (P * diagonal x * star P) a b = _ at h'
    rw [hp, Equiv.swap_apply_left, Equiv.swap_apply_right, diagonal_apply_ne _ hab.symm] at h'
    exact h'
  rw [hR, show R = _ from rfl, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul,
    smul_smul, hsq, Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.add_mul,
    Matrix.smul_mul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_one, Matrix.mul_one,
    Matrix.mul_smul, Matrix.mul_smul]
  simp only [Matrix.smul_apply, Matrix.add_apply, hzero, Matrix.diagonal_mul, Matrix.mul_diagonal,
    hpab, diagonal_apply_ne _ hab, smul_eq_mul]
  intro he
  apply h
  linear_combination 2*I*he + (x a - x b)*I_sq

private lemma test_witness (x : Fin d → ℂ) (ha : ∃ a, x a ≠ 0) (hb : ∃ a b, x a ≠ x b)
    (i j : Fin d) : ∃ u : G, C u (diagonal x) i j ≠ 0 := by
  by_cases h : i = j
  · subst j
    obtain ⟨a,ha⟩ := ha
    refine ⟨permU (Equiv.swap i a),?_⟩
    rwa [perm_entry, Equiv.swap_apply_left, diagonal_apply_eq]
  obtain ⟨a,b,hab⟩ := hb
  obtain ⟨w,hw⟩ := mixed_pair hab
  obtain ⟨σ,h1,h2⟩ := send_pair h (show a ≠ b from fun e => hab (congrArg x e))
  refine ⟨permU σ * w,?_⟩
  rwa [Unitary.conjStarAlgAut_mul_apply, perm_entry, h1, h2]

private lemma nonscalar [NeZero d] (O : M) (ht : O.trace = 0) (hn : O ≠ 0)
    (v : G) (x : Fin d → ℂ) (he : O = C v (diagonal x)) :
    (∃ a, x a ≠ 0) ∧ ∃ a b, x a ≠ x b := by
  constructor
  · by_contra! hz
    exact hn (he.trans (by simp [show x = 0 from funext hz]))
  by_contra! hc
  let z := x 0
  have hz : diagonal x = z • (1 : M) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [z, hc i 0]
    simp [hij]
  rw [hz, map_smul, map_one] at he
  rw [he, trace_smul, trace_one, Fintype.card_fin, smul_eq_mul] at ht
  have h0 := (mul_eq_zero.mp ht).resolve_right (by exact_mod_cast NeZero.ne d)
  exact hn (by rw [he, h0, zero_smul])

private lemma entry_analytic (O A : M) (i j : Fin d) :
    AnalyticAt ℝ (fun X : M => (X * O * star X) i j) A := by
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i j)
  exact (L.analyticAt _).comp ((analyticAt_id.mul (analyticAt_const (v := O))).mul
    ((starL ℝ : M ≃L[ℝ] M).analyticAt A))

/-- For any fixed traceless nonzero observable, almost every orthonormal
basis has all the nonzero entries required in (11), in fact also on the
whole diagonal. -/
public theorem observable_haar_basis [NeZero d] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    (O : M) (hO : O.IsHermitian) (ht : O.trace = 0) (hn : O ≠ 0) :
    ∀ᵐ (u : G) ∂μ, ∀ i j, C u O i j ≠ 0 := by
  let x : Fin d → ℂ := RCLike.ofReal ∘ hO.eigenvalues
  let w : G := hO.eigenvectorUnitary
  have he : O = C w (diagonal x) := hO.spectral_theorem
  obtain ⟨ha,hb⟩ := nonscalar O ht hn w x he
  rw [ae_all_iff]
  intro i
  rw [ae_all_iff]
  intro j
  obtain ⟨v,hv⟩ := test_witness x ha hb i j
  refine haar_analytic_ne_zero μ (fun X => (X * O * star X) i j)
    (fun A => entry_analytic O A i j) (v * star w) ?_
  change C (v * star w) O i j ≠ 0
  rw [Unitary.conjStarAlgAut_mul_apply, ← Unitary.conjStarAlgAut_symm, he,
    StarAlgEquiv.symm_apply_apply]
  exact hv

end QatlibQuantumMeasurement.Papers.RandUnitary09
