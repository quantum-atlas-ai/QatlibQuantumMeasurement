module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Isometric
public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A mixed state in the posterior support excludes a pure Bayes report

Lemma 2 of arXiv:1808.01072v1, for the unsquared root fidelity. We perturb
a pure report P to (1 − d t²) P + t² I. On the support of √ρ P √ρ the
possible loss is quadratic in t. On its orthogonal complement the gain
is at least t (Tr √ρ − 1), positive at every mixed state. This finite
inequality avoids differentiating a square root at a singular matrix.
-/

open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator Topology
open Matrix MeasureTheory

namespace QatlibQuantumMeasurement.Papers.FerrieMLE18

variable {d : ℕ}
local notation "Q" => Matrix (Fin d) (Fin d) ℂ

/-- State space of the posterior in Lemma 2. -/
public abbrev State (d : ℕ) := {ρ : Matrix (Fin d) (Fin d) ℂ // ρ.PosSemidef ∧ ρ.trace = 1}

/-- Root-fidelity reward in the source order, without squaring. -/
public noncomputable def rootReward (ρ σ : State d) : ℝ :=
  (CFC.sqrt (CFC.sqrt ρ.val * σ.val * CFC.sqrt ρ.val)).trace.re

private lemma re_trace_pos {A : Q} (ha : 0 ≤ A) : 0 ≤ A.trace.re :=
  (Complex.nonneg_iff.mp ha.posSemidef.trace_nonneg).1

private lemma re_trace_mono {A B : Q} (h : A ≤ B) : A.trace.re ≤ B.trace.re := by
  have hm := re_trace_pos (sub_nonneg.mpr h)
  rwa [Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hm

private lemma pair_mono {A B C : Q} (ha : 0 ≤ A) (h : B ≤ C) :
    (A * B).trace.re ≤ (A * C).trace.re := by
  obtain ⟨X, he⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp ha
  have hp := (sub_nonneg.mpr h).posSemidef.mul_mul_conjTranspose_same X
  have hm := (Complex.nonneg_iff.mp hp.trace_nonneg).1
  rw [Matrix.trace_mul_cycle, ← Matrix.star_eq_conjTranspose, ← he, Matrix.mul_sub,
    Matrix.trace_sub, Complex.sub_re, sub_nonneg] at hm
  exact hm

private lemma sand_contraction {A B : Q} (ha : A.IsHermitian) (hb : B ≤ 1) :
    A * B * A ≤ A * A := by
  have h := (sub_nonneg.mpr hb).posSemidef.mul_mul_conjTranspose_same A
  rw [ha.eq, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul] at h
  exact sub_nonneg.mp h.nonneg

private lemma state_le_one (ρ : State d) : ρ.val ≤ 1 := by
  let U := ρ.property.1.isHermitian.eigenvectorUnitary
  let V : Q := U
  let x := ρ.property.1.isHermitian.eigenvalues
  let D : Q := diagonal (fun i => (x i : ℂ))
  have he : ρ.val = V * D * Vᴴ := ρ.property.1.isHermitian.spectral_theorem
  have hleft : Vᴴ * V = 1 := U.prop.1
  have hright : V * Vᴴ = 1 := U.prop.2
  have hsum : ∑ i, x i = 1 := by
    have ht := ρ.property.2
    rw [he, Matrix.trace_mul_cycle, hleft, Matrix.one_mul,
      Matrix.trace_diagonal, ← Complex.ofReal_sum] at ht
    exact Complex.ofReal_eq_one.mp ht
  have hd : (1 - D).PosSemidef := by
    have hz : (1 : Q) - D = diagonal (fun i => (1 : ℂ) - (x i : ℂ)) := by
      ext i j
      by_cases hij : i = j <;> simp [D, hij]
    rw [hz, posSemidef_diagonal_iff]
    intro i
    apply sub_nonneg.mpr
    have hxi : x i ≤ 1 := (Finset.single_le_sum
      (f := x) (fun k _ => ρ.property.1.eigenvalues_nonneg k) (Finset.mem_univ i)).trans_eq hsum
    exact Complex.le_def.mpr ⟨hxi, rfl⟩
  have h := hd.mul_mul_conjTranspose_same V
  rw [Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, hright, ← he] at h
  exact sub_nonneg.mp h.nonneg

private lemma sqrt_le_one (ρ : State d) : CFC.sqrt ρ.val ≤ 1 := by
  simpa only [CFC.sqrt_one] using CFC.sqrt_le_sqrt _ _ (state_le_one ρ)

private noncomputable def gain (ρ : State d) : ℝ := (CFC.sqrt ρ.val).trace.re - 1

private lemma gain_nonneg (ρ : State d) :
    0 ≤ gain ρ ∧ (gain ρ = 0 → ρ.val * ρ.val = ρ.val) := by
  let S := CFC.sqrt ρ.val
  have hs : 0 ≤ S := CFC.sqrt_nonneg _
  have hρ := ρ.property.1
  have hs2 : S * S = ρ.val := CFC.sqrt_mul_sqrt_self _ hρ.nonneg
  have hsq : ρ.val * ρ.val ≤ ρ.val := by
    have h := sand_contraction hs.posSemidef.isHermitian (state_le_one ρ)
    rw [← hs2, ← Matrix.mul_assoc, hs2, Matrix.mul_assoc, hs2] at h
    exact h
  have hle : ρ.val ≤ S := by
    have h := CFC.sqrt_le_sqrt _ _ hsq
    rwa [CFC.sqrt_mul_self _ hρ.nonneg] at h
  have hm := re_trace_mono hle
  rw [ρ.property.2, Complex.one_re] at hm
  refine ⟨sub_nonneg.mpr hm, fun hz => ?_⟩
  have hp := (sub_nonneg.mpr hle).posSemidef
  have he : S - ρ.val = 0 := by
    apply hp.trace_eq_zero_iff.mp
    refine Complex.ext ?_ (Complex.nonneg_iff.mp hp.trace_nonneg).2.symm
    rw [Matrix.trace_sub, ρ.property.2]
    exact hz
  rwa [sub_eq_zero.mp he] at hs2

private lemma sqrt_scaled (c : ℝ) (hc : 0 ≤ c) {A : Q} (ha : 0 ≤ A) :
    CFC.sqrt ((c ^ 2) • A) = c • CFC.sqrt A := by
  refine CFC.sqrt_unique ?_ ((CFC.sqrt_nonneg A).posSemidef.smul hc).nonneg
  rw [Matrix.smul_mul, Matrix.mul_smul, CFC.sqrt_mul_sqrt_self _ ha, smul_smul, sq]

private noncomputable def compression (ρ P : State d) : Q :=
  CFC.sqrt ρ.val * P.val * CFC.sqrt ρ.val

private lemma compression_pos (ρ P : State d) : 0 ≤ compression ρ P := by
  have h := P.property.1.mul_mul_conjTranspose_same (CFC.sqrt ρ.val)
  rw [(CFC.sqrt_nonneg _).posSemidef.isHermitian.eq] at h
  exact h.nonneg

private lemma compression_le (ρ P : State d) : compression ρ P ≤ ρ.val :=
  (sand_contraction (CFC.sqrt_nonneg ρ.val).posSemidef.isHermitian (state_le_one P)).trans_eq
    (CFC.sqrt_mul_sqrt_self _ ρ.property.1.nonneg)

private lemma trace_real_smul (t : ℝ) (A : Q) :
    (t • A).trace.re = t * A.trace.re := by
  simp [Matrix.trace_smul, Complex.real_smul]

private lemma compression_axis (ρ P : State d) (v : Fin d → ℂ)
    (hP : P.val = vecMulVec v (star v)) :
    ∃ E : Q, 0 ≤ E ∧ E ≤ 1 ∧ E.trace.re ≤ 1 ∧
      E * CFC.sqrt (compression ρ P) = CFC.sqrt (compression ρ P) := by
  let A := compression ρ P
  have ha : 0 ≤ A := compression_pos _ _
  let p := A.trace.re
  have hp : 0 ≤ p := re_trace_pos ha
  have hp' : (p : ℂ) = A.trace :=
    Complex.ext rfl (Complex.nonneg_iff.mp ha.posSemidef.trace_nonneg).2
  have hsq : A * A = p • A := by
    let w := CFC.sqrt ρ.val *ᵥ v
    have he : A = vecMulVec w (star w) := by
      simp only [A, compression, hP, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, w,
        Matrix.star_mulVec, (CFC.sqrt_nonneg ρ.val).posSemidef.isHermitian.eq]
    rw [he, Matrix.trace_vecMulVec, dotProduct_comm] at hp'
    rw [he, Matrix.vecMulVec_mul_vecMulVec, ← hp']
    ext i j
    simp [Matrix.vecMulVec_apply, Complex.real_smul, mul_left_comm]
  change ∃ E : Q, 0 ≤ E ∧ E ≤ 1 ∧ E.trace.re ≤ 1 ∧ E * CFC.sqrt A = CFC.sqrt A
  rcases hp.eq_or_lt with h0 | hpos
  · have hzero : A = 0 := ha.posSemidef.trace_eq_zero_iff.mp (by rw [← hp', ← h0]; simp)
    exact ⟨0, le_rfl, zero_le_one, by simp, by simp [hzero]⟩
  let E := p⁻¹ • A
  have ht : E.trace = 1 := by
    rw [show E = p⁻¹ • A from rfl, Matrix.trace_smul, Complex.real_smul, ← hp',
      Complex.ofReal_inv, inv_mul_cancel₀ (by exact_mod_cast hpos.ne')]
  have hE : 0 ≤ E := (ha.posSemidef.smul (inv_nonneg.mpr hp)).nonneg
  have he : E * E = E := by
    unfold E
    rw [Matrix.smul_mul, Matrix.mul_smul, hsq, inv_smul_smul₀ hpos.ne']
  have hroot : CFC.sqrt A = Real.sqrt p • E := by
    refine CFC.sqrt_unique ?_ (hE.posSemidef.smul (Real.sqrt_nonneg _)).nonneg
    rw [Matrix.smul_mul, Matrix.mul_smul, he, smul_smul, Real.mul_self_sqrt hp]
    exact smul_inv_smul₀ hpos.ne' _
  exact ⟨E, hE, state_le_one ⟨E, hE.posSemidef, ht⟩, by simp [ht],
    by rw [hroot, Matrix.mul_smul, he]⟩

private noncomputable def perturb (P : State d) (t : ℝ) (ht : (d : ℝ) * t^2 ≤ 1) : State d :=
  ⟨(1 - d * t^2) • P.val + t^2 • (1 : Q),
    (P.property.1.smul (sub_nonneg.mpr ht)).add (PosSemidef.one.smul (sq_nonneg _)), by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, P.property.2, Matrix.trace_one,
      Complex.real_smul, Complex.real_smul, Fintype.card_fin]
    push_cast
    ring⟩

private lemma perturb_bound (ρ P : State d) (v : Fin d → ℂ) (hP : P.val = vecMulVec v (star v))
    (t : ℝ) (ht : 0 ≤ t) (ht' : (d : ℝ) * t^2 ≤ 1) :
    (1 - d * t^2) * rootReward ρ P + t * gain ρ ≤ rootReward ρ (perturb P t ht') := by
  let c : ℝ := 1 - d * t^2
  have hc : 0 ≤ c := sub_nonneg.mpr ht'
  have hc1 : c ≤ 1 := sub_le_self _ (by positivity)
  let A := compression ρ P
  let B := compression ρ (perturb P t ht')
  have ha : 0 ≤ A := compression_pos _ _
  have hb : B = c • A + (t ^ 2) • ρ.val := by
    simp only [B, A, compression, perturb, c, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, CFC.sqrt_mul_sqrt_self _ ρ.property.1.nonneg]
  have h₁ : c • CFC.sqrt A ≤ CFC.sqrt B := by
    rw [← sqrt_scaled _ hc ha]
    apply CFC.sqrt_le_sqrt
    rw [hb]
    exact (smul_le_smul_of_nonneg_right (pow_le_of_le_one hc hc1 (by decide : 2 ≠ 0)) ha).trans
      (le_add_of_nonneg_right (ρ.property.1.smul (sq_nonneg t)).nonneg)
  have h₂ : t • CFC.sqrt ρ.val ≤ CFC.sqrt B := by
    rw [← sqrt_scaled _ ht ρ.property.1.nonneg]
    apply CFC.sqrt_le_sqrt
    rw [hb]
    exact le_add_of_nonneg_left (ha.posSemidef.smul hc).nonneg
  obtain ⟨E, he, he1, he2, he3⟩ := compression_axis ρ P v hP
  change E * CFC.sqrt A = CFC.sqrt A at he3
  have hm := pair_mono he h₁
  rw [Matrix.mul_smul, he3, trace_real_smul] at hm
  have hn := pair_mono (sub_nonneg.mpr he1) h₂
  rw [Matrix.mul_smul, trace_real_smul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub,
      Complex.sub_re, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub, Complex.sub_re] at hn
  have hh := pair_mono he (sqrt_le_one ρ)
  rw [Matrix.mul_one] at hh
  change c * (CFC.sqrt A).trace.re + t * ((CFC.sqrt ρ.val).trace.re - 1) ≤
    (CFC.sqrt B).trace.re
  linarith [mul_le_mul_of_nonneg_left (hh.trans he2) ht]

private lemma sqrt_cont : Continuous (fun ρ : State d => CFC.sqrt ρ.val) :=
  CFC.continuousOn_sqrt.comp_continuous continuous_subtype_val (fun ρ => ρ.property.1.nonneg)

private lemma gain_cont : Continuous (gain (d := d)) :=
  (Complex.continuous_re.comp sqrt_cont.matrix_trace).sub continuous_const

private lemma reward_cont (P : State d) : Continuous (fun ρ : State d => rootReward ρ P) := by
  have hc : Continuous (fun ρ => compression ρ P) := (sqrt_cont.mul continuous_const).mul sqrt_cont
  have hs := CFC.continuousOn_sqrt.comp_continuous hc (fun ρ => compression_pos ρ P)
  exact Complex.continuous_re.comp hs.matrix_trace

variable [MeasurableSpace (State d)] [OpensMeasurableSpace (State d)]
  (μ : Measure (State d)) [IsProbabilityMeasure μ]

private lemma gain_integrable : Integrable gain μ := by
  refine (integrable_const (d : ℝ)).mono' gain_cont.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ρ => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (gain_nonneg ρ).1]
  have h := re_trace_mono (sqrt_le_one ρ)
  rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at h
  exact (sub_le_self _ zero_le_one).trans h

private lemma reward_integrable (P : State d) : Integrable (fun ρ => rootReward ρ P) μ := by
  refine (integrable_const (d : ℝ)).mono' (reward_cont P).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ρ => ?_)
  have he := (CFC.sqrt_le_sqrt _ _ (compression_le ρ P)).trans (sqrt_le_one ρ)
  have h := re_trace_mono he
  rw [Matrix.trace_one, Fintype.card_fin, Complex.natCast_re] at h
  rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ rootReward ρ P from re_trace_pos (CFC.sqrt_nonneg _))]
  exact h

/-- Lemma 2. For every posterior measure with a non-idempotent density
matrix in its support, every pure report admits a strictly better report
for the mean root-fidelity reward. No atom at the mixed state is required. -/
public theorem mixed_support_excludes_pure_bayes
    (σ : State d) (hs : σ ∈ μ.support) (hm : σ.val * σ.val ≠ σ.val)
    (P : State d) (v : Fin d → ℂ) (hp : P.val = vecMulVec v (star v)) :
    ∃ R : State d, (∫ ρ, rootReward ρ P ∂μ) < ∫ ρ, rootReward ρ R ∂μ := by
  let G := ∫ ρ, gain ρ ∂μ
  let B := ∫ ρ, rootReward ρ P ∂μ
  have hg : 0 < G := by
    apply (integral_pos_iff_support_of_nonneg (fun ρ => (gain_nonneg ρ).1)
      (gain_integrable μ)).mpr
    apply (Measure.mem_support_iff_forall σ).mp hs
    exact (isOpen_ne_fun gain_cont continuous_const).mem_nhds
      (fun h => hm ((gain_nonneg σ).2 h))
  have hsmall : ∀ᶠ t : ℝ in 𝓝[>] 0, (d : ℝ) * t^2 < 1 ∧ (d : ℝ) * t * B < G := by
    have hopen : IsOpen {t : ℝ | (d : ℝ) * t^2 < 1 ∧ (d : ℝ) * t * B < G} :=
      (isOpen_lt (show Continuous (fun t : ℝ => (d : ℝ) * t^2) by fun_prop)
        (continuous_const (y := (1 : ℝ)))).inter
        (isOpen_lt (show Continuous (fun t : ℝ => (d : ℝ) * t * B) by fun_prop)
          (continuous_const (y := G)))
    exact Filter.Eventually.filter_mono nhdsWithin_le_nhds
      (hopen.mem_nhds (show (0 : ℝ) ∈ _ by simp [hg]))
  have hmem : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ht, hsmall, hgain⟩ := (hmem.and hsmall).exists
  have hpos : 0 < t := ht
  let R := perturb P t hsmall.le
  refine ⟨R, ?_⟩
  have hbound : (1 - d * t^2) * B + t * G ≤ ∫ ρ, rootReward ρ R ∂μ := by
    unfold B G
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add
      ((reward_integrable μ P).const_mul _) ((gain_integrable μ).const_mul _)]
    exact integral_mono (((reward_integrable μ P).const_mul _).add
      ((gain_integrable μ).const_mul _)) (reward_integrable μ R)
      (fun ρ => perturb_bound ρ P v hp t hpos.le hsmall.le)
  apply lt_of_lt_of_le _ hbound
  change B < _
  linarith [mul_lt_mul_of_pos_left hgain hpos]

end QatlibQuantumMeasurement.Papers.FerrieMLE18
