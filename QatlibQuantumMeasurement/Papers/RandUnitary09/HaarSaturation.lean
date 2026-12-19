module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.ObservableBasis
public import QatlibQuantumMeasurement.Papers.RandUnitary09.SeparatedPhases
import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-!
# The almost-sure orbit dimension on SU(d)

Section II of arXiv:0912.2101v1. We first transport the deterministic
bound out of the eigenbasis. The lower bound uses one nonresonant
diagonal evolution in a basis adapted to the fixed observable. Analytic
nonvanishing then gives the Haar conclusion on the special unitary group.
-/

open Matrix MeasureTheory MeasureTheory.Measure Complex Unitary
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "S" => Matrix.specialUnitaryGroup (Fin d) ℂ
local notation "C" => Unitary.conjStarAlgAut ℂ M

private lemma diag_exp (x : Fin d → ℝ) :
    NormedSpace.exp (I • diagonal (RCLike.ofReal ∘ x : Fin d → ℂ)) =
    diagU (fun i => -x i) := by
  rw [← Matrix.diagonal_smul, Matrix.exp_diagonal, diagU]
  congr 1
  funext i
  rw [Pi.coe_exp, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
    RCLike.ofReal_eq_complex_ofReal, mul_comm, ← Complex.exp_eq_exp_ℂ]
  apply Complex.ext <;> simp [freqRatio]

/-- A unitary can be diagonalized with the phase convention used in (5). -/
public theorem unitary_diagonalization (u : G) : ∃ (v : G) (φ : Fin d → ℝ), (u : M) = C v (diagU φ) := by
  let A : M := argSelfAdjoint u
  have ha : A.IsHermitian := (argSelfAdjoint u).2
  let v : G := ha.eigenvectorUnitary
  refine ⟨v,fun i => -ha.eigenvalues i,?_⟩
  have hu : (u : M) = NormedSpace.exp (I • A) := by
    exact congrArg Subtype.val (unitary_argument u).symm
  have hi : (v : M)⁻¹ = star (v : M) := Matrix.inv_eq_right_inv v.2.2
  have he : A = C v (diagonal (RCLike.ofReal ∘ ha.eigenvalues)) := ha.spectral_theorem
  rw [hu]
  conv_lhs => rw [he]
  rw [← map_smul, Unitary.conjStarAlgAut_apply, ← hi,
    Matrix.exp_conj _ _ (Unitary.isUnit_coe (U := v)), diag_exp, hi,
    Unitary.conjStarAlgAut_apply]

/-- Unitary conjugation transports the whole measurement sequence. -/
public theorem orbit_conj (v : G) (U O : M) (n : ℕ) :
    C v (orbit U O n) = orbit (C v U) (C v O) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [orbit_succ, map_mul, ← star_eq_conjTranspose, map_star, ih]

private lemma undo (v : G) (X : M) : C v (C (star v) X) = X := by
  rw [← Unitary.conjStarAlgAut_symm, StarAlgEquiv.apply_symm_apply]

/-- The universal bound (3) for every unitary in the original coordinates,
including repeated eigenphases. -/
public theorem orbital_upper (u : G) (O : M) :
    Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit u O))) ≤ d*d-d+1 := by
  obtain ⟨v,φ,hv⟩ := unitary_diagonalization u
  let L : M ≃ₗ[ℂ] M := (C v).toAlgEquiv.toLinearEquiv
  let Y := C (star v) O
  have he : orbit u O = L ∘ orbit (diagU φ) Y := by
    funext n
    change orbit u O n = C v (orbit (diagU φ) (C (star v) O) n)
    rw [orbit_conj, undo, hv]
  have hr : Set.range (orbit u O) = (L : M →ₗ[ℂ] M) '' Set.range (orbit (diagU φ) Y) := by
    rw [he, Set.range_comp]
    rfl
  rw [hr, ← Submodule.map_span, L.finrank_map_eq]
  exact orbit_span_finrank_le _ _

private lemma witness [NeZero d] (O : M) (ho : O.IsHermitian) (ht : O.trace = 0)
    (hn : O ≠ 0) :
    ∃ u : G, LinearIndependent ℂ (fun i : Fin (d*d-d+1) => orbit u O i.val) := by
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact_unitary
  obtain ⟨w,hw⟩ := (observable_haar_basis Measure.haar O ho ht hn).exists
  obtain ⟨φ,h1,h2⟩ := exists_separated_phases d
  let U := C (star w) (diagU φ)
  have hu : U ∈ unitary M := by
    apply Matrix.mem_unitaryGroup_iff.mpr
    unfold U
    rw [← map_star, ← map_mul, star_eq_conjTranspose, (diagU_unitary φ).1, map_one]
  refine ⟨⟨U,hu⟩,?_⟩
  have he : (C w).toAlgEquiv.toLinearMap ∘ (fun i : Fin (d*d-d+1) => orbit U O i.val) =
      fun i : Fin (d*d-d+1) => orbit (diagU φ) (C w O) i.val := by
    funext i
    change C w (orbit U O i.val) = _
    rw [orbit_conj, show C w U = diagU φ from undo w _]
  apply LinearIndependent.of_comp (C w).toAlgEquiv.toLinearMap
  rw [he]
  exact (orbit_eq11_saturation φ (C w O) ⟨0,hw 0 0⟩ (fun i j _ => hw i j) h1 h2).1

/-- The almost-sure assertion following (11). Each fixed nonzero
traceless Hermitian observable has a record of exactly d²−d+1 independent
directions under Haar sampling on SU(d). -/
public theorem haar_saturation_eq11 [NeZero d] [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) [IsMulLeftInvariant ν] [SFinite ν]
    (O : M) (ho : O.IsHermitian) (ht : O.trace = 0) (hn : O ≠ 0) :
    ∀ᵐ (u : S) ∂ν, LinearIndependent ℂ (fun i : Fin (d*d-d+1) => orbit u O i.val) ∧
      Module.finrank ℂ (Submodule.span ℂ (Set.range (orbit u O))) = d*d-d+1 := by
  obtain ⟨v,hv⟩ := witness O ho ht hn
  filter_upwards [independent_haar_record ν O v hv] with u hu
  refine ⟨hu, le_antisymm (orbital_upper (d := d) ⟨u.1,u.2.1⟩ O) ?_⟩
  have he := finrank_span_eq_card hu
  rw [Fintype.card_fin] at he
  refine he.ge.trans (Submodule.finrank_mono <| Submodule.span_mono ?_)
  rintro _ ⟨i,rfl⟩
  exact ⟨i.val,rfl⟩

end QatlibQuantumMeasurement.Papers.RandUnitary09
