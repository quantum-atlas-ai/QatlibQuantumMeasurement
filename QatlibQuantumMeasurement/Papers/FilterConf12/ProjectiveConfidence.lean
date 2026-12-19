module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Relative-entropy confidence under projective readout

Cui et al., arXiv:1207.3942v1, §V, Eqs. (17)–(18). The projectors act on
the joint system. In particular, a basis measurement of the apparatus uses
`I ⊗ |j⟩⟨j|`. The proof applies to any orthogonal resolution of the identity.
All matrices here are finite-dimensional. Zero eigenvalues are allowed.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.FilterConf12

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]

/-- The orthogonality and completeness assumptions on the readout in §V. -/
public structure ProjectiveReadout (P : J → Matrix ι ι ℂ) : Prop where
  hermitian : ∀ i, (P i)ᴴ = P i
  idem : ∀ i, P i * P i = P i
  orthogonal : ∀ i j, i ≠ j → P i * P j = 0
  complete : ∑ i, P i = 1

/-- The joint state after nonselective measurement in Eq. (17). -/
public noncomputable def readoutState (P : J → Matrix ι ι ℂ) (ρ : Matrix ι ι ℂ) :=
  ∑ i, P i * ρ * P i

/-- Von Neumann entropy with the natural logarithm and `0 log 0 = 0`. -/
public noncomputable def stateEntropy (ρ : Matrix ι ι ℂ) : ℝ :=
  -(ρ * CFC.log ρ).trace.re

/-- Eq. (17) in the source ordering. The readout theorem checks support inclusion
so the trace formula remains valid for singular states. -/
public noncomputable def projectiveConfidence (ρ : Matrix ι ι ℂ) (P : J → Matrix ι ι ℂ) : ℝ :=
  -(ρ * CFC.log (readoutState P ρ)).trace.re - stateEntropy ρ

namespace ProjectiveReadout

variable {P : J → Matrix ι ι ℂ} {ρ : Matrix ι ι ℂ}

private lemma block (hp : ProjectiveReadout P) (i : J) :
    P i * readoutState P ρ = P i * ρ * P i ∧
    readoutState P ρ * P i = P i * ρ * P i := by
  classical
  constructor
  · rw [readoutState, Finset.mul_sum, Finset.sum_eq_single i]
    · rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem]
    · intro j _ hji
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.orthogonal _ _ hji.symm,
        Matrix.zero_mul, Matrix.zero_mul]
    · simp
  · rw [readoutState, Finset.sum_mul, Finset.sum_eq_single i]
    · rw [Matrix.mul_assoc, hp.idem]
    · intro j _ hji
      rw [Matrix.mul_assoc, hp.orthogonal _ _ hji, Matrix.mul_zero]
    · simp

private lemma preservesTrace (hp : ProjectiveReadout P) (ρ A : Matrix ι ι ℂ)
    (hA : ∀ i, Commute A (P i)) :
    (readoutState P ρ * A).trace = (ρ * A).trace := by
  rw [readoutState, Finset.sum_mul, Matrix.trace_sum]
  calc
    _ = ∑ i, (P i * (ρ * A)).trace := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Matrix.mul_assoc (P i * ρ), ← (hA i).eq, ← Matrix.mul_assoc,
        Matrix.trace_mul_comm _ (P i), ← Matrix.mul_assoc, ← Matrix.mul_assoc, hp.idem,
        Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.trace_sum, ← Finset.sum_mul, hp.complete, Matrix.one_mul]

private lemma psd (hp : ProjectiveReadout P) (hρ : ρ.PosSemidef) :
    (readoutState P ρ).PosSemidef := by
  apply Matrix.nonneg_iff_posSemidef.mp
  refine Finset.sum_nonneg fun i _ => Matrix.nonneg_iff_posSemidef.mpr ?_
  simpa only [hp.hermitian i] using hρ.conjTranspose_mul_mul_same (P i)

/-- For a positive state, a vector killed by the readout state also lies in the
original kernel. This rules out the infinite branch of relative entropy. -/
public theorem support (hp : ProjectiveReadout P) (hρ : ρ.PosSemidef)
    (v : ι → ℂ) (hv : readoutState P ρ *ᵥ v = 0) : ρ *ᵥ v = 0 := by
  have hzero (i : J) : ρ *ᵥ (P i *ᵥ v) = 0 := by
    apply hρ.dotProduct_mulVec_zero_iff.mp
    rw [star_mulVec, hp.hermitian, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec,
      ← (hp.block (ρ := ρ) i).1, ← mulVec_mulVec, hv]
    simp
  have hvsum : ∑ i, P i *ᵥ v = v := by
    rw [← Matrix.sum_mulVec, hp.complete, Matrix.one_mulVec]
  rw [← hvsum, Matrix.mulVec_sum]
  simp [hzero]

/-- The readout is a density matrix and its entropy increase equals the
relative-entropy confidence of Eq. (18). -/
public theorem confidence_eq (hp : ProjectiveReadout P) (hρ : ρ.PosSemidef)
    (ht : ρ.trace = 1) :
    (readoutState P ρ).PosSemidef ∧ (readoutState P ρ).trace = 1 ∧
      projectiveConfidence ρ P = stateEntropy (readoutState P ρ) - stateEntropy ρ := by
  have hlog (i : J) : Commute (CFC.log (readoutState P ρ)) (P i) := by
    have hc : Commute (readoutState P ρ) (P i) :=
      (hp.block i).2.trans (hp.block i).1.symm
    exact hc.cfc_real Real.log
  refine ⟨hp.psd hρ, ?_, ?_⟩
  · simpa [ht] using hp.preservesTrace ρ 1 (fun i => Commute.one_left _)
  · unfold projectiveConfidence stateEntropy
    rw [hp.preservesTrace _ _ hlog]

end ProjectiveReadout

private lemma entropy_cfc {ρ : Matrix ι ι ℂ} (hρ : ρ.IsHermitian) :
    stateEntropy ρ = (cfc Real.negMulLog ρ).trace.re := by
  have hc : ContinuousOn Real.log (spectrum ℝ ρ) := by
    rw [hρ.spectrum_real_eq_range_eigenvalues]
    exact (Set.finite_range hρ.eigenvalues).continuousOn (f := Real.log)
  have he : Real.negMulLog = fun x : ℝ => -(x * Real.log x) := by
    ext x
    simp [Real.negMulLog]
  rw [he, cfc_neg, cfc_mul (fun x : ℝ => x) Real.log ρ continuous_id.continuousOn hc,
    cfc_id' ℝ ρ hρ.isSelfAdjoint, Matrix.trace_neg, Complex.neg_re]
  rfl

/-- The minimum in Eq. (18) over a compact continuous family of projective
readouts exists. Confidence is at least the corresponding one-sided discord
and equality holds exactly at an entropy-minimizing readout. -/
public theorem confidence_ge_minimum {B : Type*} [TopologicalSpace B] [CompactSpace B]
    (P : B → J → Matrix ι ι ℂ) (hp : ∀ b, ProjectiveReadout (P b))
    (hc : ∀ j, Continuous (fun b => P b j))
    (ρ : Matrix ι ι ℂ) (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (b : B) :
    let S := fun u => stateEntropy (readoutState (P u) ρ)
    let D := sInf (Set.range S) - stateEntropy ρ
    (∃ u, S u = sInf (Set.range S)) ∧ D ≤ projectiveConfidence ρ (P b) ∧
      (projectiveConfidence ρ (P b) = D ↔ ∀ u, S b ≤ S u) := by
  intro S D
  have hcont : Continuous (fun u => readoutState (P u) ρ) :=
    continuous_finsetSum _ fun i _ => ((hc i).mul continuous_const).mul (hc i)
  have hherm (u : B) := ((hp u).psd hρ).isHermitian
  have hS : Continuous S := by
    have h := Continuous.cfc_of_mem_nhdsSet Real.negMulLog (s := Set.univ)
      Filter.univ_mem hcont (fun u => (hherm u).isSelfAdjoint) Real.continuous_negMulLog.continuousOn
    have he : S = fun u => (cfc Real.negMulLog (readoutState (P u) ρ)).trace.re :=
      funext fun u => entropy_cfc (hherm u)
    rw [he]
    exact Complex.continuous_re.comp h.matrix_trace
  obtain ⟨u, _, hmin⟩ :=
    isCompact_univ.exists_isMinOn ⟨b, Set.mem_univ b⟩ hS.continuousOn
  have hle (v : B) : S u ≤ S v := hmin (Set.mem_univ v)
  have least : IsLeast (Set.range S) (S u) := by
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨v, rfl⟩
    exact hle v
  refine ⟨⟨u, least.csInf_eq.symm⟩, ?_⟩
  unfold D
  rw [least.csInf_eq, ((hp b).confidence_eq hρ ht).2.2]
  change S u - _ ≤ S b - _ ∧ (S b - _ = S u - _ ↔ _)
  refine ⟨sub_le_sub_right (hle b) _, ?_⟩
  rw [sub_left_inj]
  exact ⟨fun h v => h ▸ hle v, fun h => le_antisymm (h u) (hle b)⟩


open scoped Kronecker

variable (S : Type*) [Fintype S] [DecidableEq S] [DecidableEq J]

/-- The projectors for a change of basis on the apparatus alone. The columns of
`U` are the measured apparatus states and the system factor is untouched. -/
public noncomputable def apparatusProjectors (U : unitary (Matrix J J ℂ)) (i : J) :
    Matrix (S × J) (S × J) ℂ :=
  (1 : Matrix S S ℂ) ⊗ₖ ((U : Matrix J J ℂ) * single i i 1 * (U : Matrix J J ℂ)ᴴ)

private lemma apparatus_readout (U : unitary (Matrix J J ℂ)) :
    ProjectiveReadout (apparatusProjectors S U) := by
  let A := (U : Matrix J J ℂ)
  let e (i : J) : Matrix J J ℂ := single i i 1
  have hA : Aᴴ * A = 1 := U.property.1
  have hA' : A * Aᴴ = 1 := U.property.2
  have hmul (i j : J) :
      apparatusProjectors S U i * apparatusProjectors S U j =
        (1 : Matrix S S ℂ) ⊗ₖ (A * (e i * e j) * Aᴴ) := by
    change ((1 : Matrix S S ℂ) ⊗ₖ (A * e i * Aᴴ)) *
      ((1 : Matrix S S ℂ) ⊗ₖ (A * e j * Aᴴ)) = _
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_assoc (A * e i),
      ← Matrix.mul_assoc Aᴴ, ← Matrix.mul_assoc Aᴴ, hA, Matrix.one_mul]
    simp only [Matrix.mul_assoc]
  constructor
  · intro i
    simp [apparatusProjectors, conjTranspose_kronecker, conjTranspose_single, Matrix.mul_assoc]
  · intro i
    rw [hmul]
    simp [apparatusProjectors, e, A]
  · intro i j hij
    rw [hmul]
    simp [e, hij]
  · have hs : (∑ i, A * e i * Aᴴ) = 1 := by
      rw [← Finset.sum_mul, ← Finset.mul_sum, show (∑ i, e i) = 1 from sum_single_one,
        Matrix.mul_one, hA']
    suffices (∑ i, apparatusProjectors S U i) =
        (1 : Matrix S S ℂ) ⊗ₖ (∑ i, A * e i * Aᴴ) by
      rw [this, hs, one_kronecker_one]
    ext ⟨a, i⟩ ⟨b, j⟩
    simp only [Matrix.sum_apply, apparatusProjectors, kronecker_apply, Finset.mul_sum, A, e]

private lemma compact_bases [Nonempty J] :
    CompactSpace (unitary (Matrix J J ℂ)) := by
  have hclosed : IsClosed (unitary (Matrix J J ℂ) : Set (Matrix J J ℂ)) :=
    (isClosed_eq (continuous_id.star.mul continuous_id) continuous_const).inter
      (isClosed_eq (continuous_id.mul continuous_id.star) continuous_const)
  apply isCompact_iff_compactSpace.mp
  refine (isCompact_closedBall (0 : Matrix J J ℂ) 1).of_isClosed_subset hclosed ?_
  intro U hU
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (CStarRing.norm_of_mem_unitary hU).le

/-- Eq. (18) for every finite joint state and every orthonormal apparatus
basis, including singular input and output states. The minimizing basis is
obtained over the full unitary group of the apparatus. -/
public theorem confidence_discord_eq18 [Nonempty J] (ρ : Matrix (S × J) (S × J) ℂ)
    (hρ : ρ.PosSemidef) (ht : ρ.trace = 1) (U : unitary (Matrix J J ℂ)) :
    let σ := fun V => readoutState (apparatusProjectors S V) ρ
    let C := projectiveConfidence ρ (apparatusProjectors S U)
    let D := sInf (Set.range fun V => stateEntropy (σ V)) - stateEntropy ρ
    (σ U).PosSemidef ∧ (σ U).trace = 1 ∧
    (∀ v, σ U *ᵥ v = 0 → ρ *ᵥ v = 0) ∧
    C = stateEntropy (σ U) - stateEntropy ρ ∧
    (∃ V, D = stateEntropy (σ V) - stateEntropy ρ) ∧
    D ≤ C ∧ (C = D ↔ ∀ V, stateEntropy (σ U) ≤ stateEntropy (σ V)) := by
  intro σ C D
  let : CompactSpace (unitary (Matrix J J ℂ)) := compact_bases
  have hc (i : J) : Continuous (fun V => apparatusProjectors S V i) := by
    apply continuous_matrix
    rintro ⟨a, j⟩ ⟨b, k⟩
    simp only [apparatusProjectors, kronecker_apply]
    have hv : Continuous (fun V : unitary (Matrix J J ℂ) => (V : Matrix J J ℂ)) :=
      continuous_subtype_val
    exact continuous_const.mul (((hv.mul continuous_const).mul hv.matrix_conjTranspose).matrix_elem j k)
  obtain ⟨hpsd, htr, hconf⟩ := (apparatus_readout S U).confidence_eq hρ ht
  obtain ⟨⟨V, hV⟩, hD, heq⟩ :=
    confidence_ge_minimum (apparatusProjectors S) (apparatus_readout S) hc ρ hρ ht U
  exact ⟨hpsd, htr, (apparatus_readout S U).support hρ, hconf,
    ⟨V, congrArg (· - stateEntropy ρ) hV.symm⟩, hD, heq⟩

end QatlibQuantumMeasurement.Papers.FilterConf12
