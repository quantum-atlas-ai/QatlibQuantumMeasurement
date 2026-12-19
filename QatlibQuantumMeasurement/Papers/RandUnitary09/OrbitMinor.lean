module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.HaarAnalytic
public import QatlibQuantumMeasurement.Papers.RandUnitary09.UnitaryOrbit
import Mathlib.MeasureTheory.Group.Prod
import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Generic independence of an observable record

A record that is independent at one unitary has a nonzero minor in
suitable linear coordinates. This minor is real analytic in the matrix
and invariant under scalar phases. The latter property passes the
almost-sure result from U(d) to SU(d).
-/

open MeasureTheory MeasureTheory.Measure Matrix
open scoped Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d m : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "S" => Matrix.specialUnitaryGroup (Fin d) ℂ

/-- Compactness for the Haar construction in finite dimension. -/
public theorem compact_unitary [NeZero d] : IsCompact (unitary M : Set M) := by
  refine (isCompact_sphere (0 : M) 1).of_isClosed_subset isClosed_unitary ?_
  exact fun _ h => Metric.mem_sphere.mpr (by rw [dist_zero_right, CStarRing.norm_of_mem_unitary h])

/-- Multiplication by a scalar phase puts a unitary in SU(d). -/
public theorem phase_normalize [NeZero d] (u : G) :
    ∃ z : ℂ, star z * z = 1 ∧ (z • (u : M)) ∈ Matrix.specialUnitaryGroup (Fin d) ℂ := by
  have hu : star (u : M).det * (u : M).det = 1 := by
    rw [← det_conjTranspose, ← det_mul, show (u : M)ᴴ * (u : M) = 1 from u.property.1, det_one]
  obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (star (u : M).det) (Nat.pos_of_ne_zero (NeZero.ne d))
  have hu' : ‖(u : M).det‖ = 1 := by
    have h := congrArg norm hu
    rw [norm_mul, norm_star, norm_one] at h
    nlinarith [norm_nonneg (u : M).det]
  have hzn : ‖z‖ = 1 := by
    apply (pow_left_strictMonoOn₀ (n := d) (NeZero.ne d)).injOn (norm_nonneg _) zero_le_one
    change ‖z‖ ^ d = (1:ℝ)^d
    rw [← norm_pow, hz, norm_star, hu', one_pow]
  have hs : star z * z = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hzn]
    norm_num
  refine ⟨z,hs, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨?_,?_⟩⟩
  · change z • (u : M) ∈ unitary M
    rw [Unitary.mem_iff]
    simp only [star_smul, smul_mul_assoc, mul_smul_comm, smul_smul, hs, mul_comm z (star z),
      one_smul, u.property.1, u.property.2, and_self]
  · rw [det_smul, Fintype.card_fin, hz, hu]

private lemma lift_su [NeZero d] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    [MeasurableSpace S] [BorelSpace S] (ν : Measure S) [IsMulLeftInvariant ν] [SFinite ν]
    (f : M → ℂ) (hf : ∀ x, AnalyticAt ℝ f x) (v : G) (hv : f v ≠ 0)
    (hi : ∀ z : ℂ, star z * z = 1 → ∀ A : M, f (z • A) = f A) :
    ∀ᵐ (g : S) ∂ν, f g ≠ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP : MeasurableSet {x : S × G | f ((x.2 : M) * x.1) ≠ 0} := by
    have ha : Continuous (fun x : S × G => f ((x.2 : M) * x.1)) :=
      hc.comp ((continuous_subtype_val.comp continuous_snd).mul
        (continuous_subtype_val.comp continuous_fst))
    exact (measurableSet_eq_fun ha.measurable measurable_const).compl
  have hh : ∀ᵐ (u : S) ∂ν, ∀ᵐ (g : G) ∂μ, f ((g : M) * u) ≠ 0 := by
    refine ae_of_all _ fun u => ?_
    let w : G := ⟨u.1,u.2.1⟩
    have h := (quasiMeasurePreserving_mul_right μ w).ae
      (p := fun g : G => f g ≠ 0) (haar_analytic_ne_zero μ f hf v hv)
    exact h
  rw [ae_ae_comm hP] at hh
  obtain ⟨w,hw⟩ := hh.exists
  obtain ⟨z,hz,hzw⟩ := phase_normalize w
  let k : S := ⟨_,hzw⟩
  apply (eventually_mul_left_iff ν k (p := fun u => f u ≠ 0)).mp
  filter_upwards [hw] with u hu
  change f (z • (w : M) * (u : M)) ≠ 0
  rwa [smul_mul_assoc, hi z hz]

private lemma analytic_orbit (O A : M) (n : ℕ) :
    AnalyticAt ℝ (fun X => orbit X O n) A := by
  induction n with
  | zero => exact analyticAt_const
  | succ n ih =>
    have h : AnalyticAt ℝ (fun X : M => Xᴴ) A :=
      (starL ℝ : M ≃L[ℝ] M).analyticAt A
    exact (h.mul ih).mul analyticAt_id

/-- Scalar phases disappear from every record operator. -/
public theorem phase_orbit (O A : M) (n : ℕ) (z : ℂ) (hz : star z * z = 1) :
    orbit (z • A) O n = orbit A O n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [orbit_succ, orbit_succ A, ih, conjTranspose_smul, smul_mul_assoc, smul_mul_assoc,
      mul_smul_comm, smul_smul, hz, one_smul]

private noncomputable def minorRecord (P : M →ₗ[ℂ] (Fin m → ℂ)) (O A : M) :
    Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun i j => P (orbit A O i.val) j

private lemma analytic_minor (P : M →ₗ[ℂ] (Fin m → ℂ)) (O A : M) :
    AnalyticAt ℝ (fun X => (minorRecord P O X).det) A := by
  simp_rw [Matrix.det_apply']
  refine Finset.analyticAt_fun_sum _ fun σ _ => analyticAt_const.mul ?_
  refine Finset.analyticAt_fun_prod _ fun j _ => ?_
  let L : M →L[ℝ] ℂ := LinearMap.toContinuousLinearMap
    (((LinearMap.proj j).comp P).restrictScalars ℝ)
  exact (L.analyticAt _).comp (analytic_orbit O A (σ j).val)

/-- Almost-sure rank from a single independent length-m record. Here ν
can be any finite left-invariant measure on the special unitary group. -/
public theorem independent_haar_record [NeZero d] [MeasurableSpace S] [BorelSpace S]
    (ν : Measure S) [IsMulLeftInvariant ν] [SFinite ν]
    (O : M) (v : G) (hv : LinearIndependent ℂ (fun i : Fin m => orbit v O i.val)) :
    ∀ᵐ (u : S) ∂ν, LinearIndependent ℂ (fun i : Fin m => orbit u O i.val) := by
  let X := fun i : Fin m => orbit v O i.val
  obtain ⟨P,hP⟩ := (Fintype.linearCombination ℂ X).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hv))
  have he : minorRecord P O v = 1 := by
    ext i j
    have ha := LinearMap.congr_fun hP (Pi.single i 1)
    rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
      LinearMap.id_apply] at ha
    change P (X i) j = _
    rw [ha, Pi.single_apply, Matrix.one_apply]
    simp only [eq_comm]
  have hi (z : ℂ) (hz : star z * z = 1) (A : M) :
      (minorRecord P O (z • A)).det = (minorRecord P O A).det := by
    simp only [minorRecord, phase_orbit O A _ z hz]
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  let : CompactSpace G := isCompact_iff_compactSpace.mp compact_unitary
  let μ : Measure G := Measure.haar
  have hh := lift_su μ ν (fun A => (minorRecord P O A).det) (analytic_minor P O) v
    (by rw [he, det_one]; exact one_ne_zero) hi
  filter_upwards [hh] with u hu
  exact LinearIndependent.of_comp P (Matrix.linearIndependent_rows_of_det_ne_zero hu)

end QatlibQuantumMeasurement.Papers.RandUnitary09
