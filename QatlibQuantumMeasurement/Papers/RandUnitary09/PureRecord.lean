module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.HaarSaturation
import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Analysis.Analytic.Linear

/-!
# Almost-everywhere pure-state reconstruction

Section III, p. 5 of arXiv:0912.2101v1. A saturated record determines
all off-diagonal entries in the eigenbasis. For d ≥ 3 the reconstruction
needs a triangle of nonzero entries. A Haar column has no zero coordinate
almost surely in any fixed basis. Its ray has the Fubini–Study law.
-/

open Matrix MeasureTheory MeasureTheory.Measure Unitary
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "S" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "C" => Unitary.conjStarAlgAut ℂ M
local notation "N" => d*d-d+1

private lemma count : Fintype.card (Option (offDiagIndex d)) = N := by
  let E : {p : Fin d × Fin d // p.1 = p.2} ≃ Fin d :=
    ⟨fun p => p.1.1, fun i => ⟨(i,i),rfl⟩,
      fun p => Subtype.ext (Prod.ext rfl p.2), fun _ => rfl⟩
  rw [Fintype.card_option]
  congr 1
  change Fintype.card {p : Fin d × Fin d // ¬ p.1 = p.2} = _
  rw [Fintype.card_subtype_compl, Fintype.card_congr E, Fintype.card_prod, Fintype.card_fin]

private lemma offdiag_data (φ : Fin d → ℝ) (A X Y : M)
    (hi : LinearIndependent ℂ (fun t : Fin N => orbit (diagU φ) A t.val))
    (he : ∀ t : Fin N, (orbit (diagU φ) A t.val * X).trace =
      (orbit (diagU φ) A t.val * Y).trace) :
    ∀ i j, i ≠ j → X i j = Y i j := by
  let r := fun t : Fin N => orbit (diagU φ) A t.val
  let B := Submodule.span ℂ (Set.range r)
  let gen : Option (offDiagIndex d) → M
    | none => diagPart A
    | some p => single p.1.1 p.1.2 1
  have hb : B = Submodule.span ℂ (Set.range gen) := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [show B = _ from rfl, Submodule.span_le]
      rintro _ ⟨t,rfl⟩
      unfold r
      rw [orbit_eq6_decomp]
      refine Submodule.add_mem _ (Submodule.subset_span ⟨none,rfl⟩) ?_
      exact Submodule.sum_mem _ fun p _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨some p,rfl⟩)
    · have hr : Module.finrank ℂ B = N := (finrank_span_eq_card hi).trans (Fintype.card_fin _)
      classical
      rw [hr, ← count, show Set.range gen = ↑(Finset.univ.image gen) by simp]
      exact (finrank_span_finset_le_card _).trans Finset.card_image_le
  have htrace (Z : M) (hz : Z ∈ B) : (Z * X).trace = (Z * Y).trace := by
    induction hz using Submodule.span_induction with
    | mem x hx => obtain ⟨t,rfl⟩ := hx; exact he t
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, hx]
  intro i j hij
  have hm : single j i (1 : ℂ) ∈ B := by
    rw [hb]
    exact Submodule.subset_span ⟨some ⟨(j,i),hij.symm⟩,rfl⟩
  simpa only [trace_single_mul, one_smul] using htrace _ hm

/-- Outer product of the vector with its adjoint. -/
@[expose] public def rayMatrix (x : Fin d → ℂ) : M := vecMulVec x (star x)

private lemma recover (hd : 3 ≤ d) (x y : Fin d → ℂ) (hx : ∀ k, x k ≠ 0)
    (h : ∀ i j, i ≠ j → rayMatrix x i j = rayMatrix y i j) :
    rayMatrix x = rayMatrix y := by
  ext i j
  by_cases hij : i = j
  · subst j
    obtain ⟨j,k,h1,h2,h3⟩ : ∃ j k : Fin d, i ≠ j ∧ i ≠ k ∧ k ≠ j := by
      let a : Fin d := ⟨0,by omega⟩
      let b : Fin d := ⟨1,by omega⟩
      let c : Fin d := ⟨2,by omega⟩
      by_cases hi : i = a
      · exact ⟨b,c,by subst i; simp [a,b,c,Fin.ext_iff]⟩
      by_cases hi' : i = b
      · exact ⟨a,c,by subst i; simp [a,b,c,Fin.ext_iff]⟩
      exact ⟨a,b,hi,hi',by simp [a,b,Fin.ext_iff]⟩
    have identity (v : Fin d → ℂ) :
        rayMatrix v i i * rayMatrix v k j = rayMatrix v i j * rayMatrix v k i := by
      simp only [rayMatrix, vecMulVec_apply]
      ring
    have hn : rayMatrix x k j ≠ 0 := mul_ne_zero (hx k) (star_ne_zero.mpr (hx j))
    apply mul_right_cancel₀ hn
    rw [identity, h i j h1, h k i h2.symm, ← identity, h k j h3]
  exact h i j hij

private lemma ray_conj (u : G) (x : Fin d → ℂ) :
    C u (rayMatrix x) = rayMatrix ((u : M) *ᵥ x) := by
  rw [Unitary.conjStarAlgAut_apply, rayMatrix, rayMatrix, mul_vecMulVec, vecMulVec_mul,
    star_mulVec, star_eq_conjTranspose]

private lemma invariant_trace (u : G) (X Y : M) :
    (C u X * C u Y).trace = (X * Y).trace := by
  rw [← map_mul, Unitary.conjStarAlgAut_apply, trace_mul_cycle, Unitary.coe_star_mul_self,
    Matrix.one_mul]

private lemma column_nonzero [NeZero d] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ] :
    ∀ᵐ (w : G) ∂μ, ∀ i, (w : M) i 0 ≠ 0 := by
  rw [ae_all_iff]
  intro i
  let σ := Equiv.swap i (0 : Fin d)
  let w : G := ⟨σ.permMatrix ℂ, Matrix.mem_unitaryGroup_iff.mpr (by
    rw [star_eq_conjTranspose, conjTranspose_permMatrix, ← permMatrix_mul,
      inv_mul_cancel, permMatrix_one])⟩
  let L := LinearMap.toContinuousLinearMap (Matrix.entryLinearMap ℝ ℂ i (0 : Fin d))
  exact haar_analytic_ne_zero μ L L.analyticAt w (by
    change σ.permMatrix ℂ i 0 ≠ 0
    simp [σ, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply])

/-- A full-length saturated record identifies Haar-almost every pure
state among all pure states. The competing vector need not have full
support, nor is a prior nonzero denominator assumed. -/
public theorem saturated_pure_reconstruction [NeZero d] (hd : 3 ≤ d)
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    (u : G) (O : M) (hi : LinearIndependent ℂ (fun t : Fin N => orbit u O t.val)) :
    ∀ᵐ (w : G) ∂μ, let x := fun i => (w : M) i 0
      ∀ y : Fin d → ℂ, (∀ t : Fin N,
        (orbit u O t.val * rayMatrix x).trace = (orbit u O t.val * rayMatrix y).trace) →
        rayMatrix x = rayMatrix y := by
  obtain ⟨v,φ,hv⟩ := unitary_diagonalization u
  let B := star v
  let A := C B O
  have hdg : C B (u : M) = diagU φ := by
    rw [hv, show B = _ from rfl, ← Unitary.conjStarAlgAut_symm, StarAlgEquiv.symm_apply_apply]
  have hc (n : ℕ) : C B (orbit u O n) = orbit (diagU φ) A n := by
    rw [orbit_conj, hdg]
  have hi' : LinearIndependent ℂ (fun t : Fin N => orbit (diagU φ) A t.val) := by
    simp_rw [← hc]
    exact hi.map' (C B).toAlgEquiv.toLinearMap (LinearMap.ker_eq_bot.mpr (C B).injective)
  have hw := (eventually_mul_left_iff μ B (p := fun w => ∀ i, (w : M) i 0 ≠ 0)).mpr
    (column_nonzero μ)
  filter_upwards [hw] with w h
  intro x y he
  apply (C B).injective
  change C B (rayMatrix x) = C B (rayMatrix y)
  rw [ray_conj, ray_conj]
  apply recover hd ((B : M) *ᵥ x) ((B : M) *ᵥ y) (fun i => h i)
  apply offdiag_data _ _ _ _ hi'
  intro t
  rw [← hc, ← ray_conj, ← ray_conj, invariant_trace, invariant_trace]
  exact he t

end QatlibQuantumMeasurement.Papers.RandUnitary09
