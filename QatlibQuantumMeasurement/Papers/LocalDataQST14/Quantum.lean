module

public import QatlibQuantumMeasurement.Papers.LocalDataQST14.LocalDataReconstruction
public import QatlibQuantumMeasurement.Papers.IncompVerif12.MlmeVerification
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
import QatlibQuantumMeasurement.Papers.MaxEntVar13.MaxEntVariational

/-!
# Local reconstruction on density matrices

Matching a local Hamiltonian means matching the expectations of
each of its terms. For the information-theoretic step we expose
exactly the midpoint inequality invoked from [19] on page 4.
-/

open Matrix Finset
open scoped ComplexOrder
namespace QatlibQuantumMeasurement.Papers.LocalDataQST14
open IncompVerif12 (vnEntropy)
noncomputable section

variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- The compatible density matrices for the selected operators. -/
@[expose] public def fiber (A : ι → M) (ρ : M) :=
  {X : M | IsState X ∧ ∀ i, (A i * X).trace = (A i * ρ).trace}

/-- The spectral von Neumann entropy on a state. -/
@[expose] public def S (X : M) : ℝ :=
  if h : X.IsHermitian then vnEntropy X h else 0

/-- Reference [19] as invoked just below (22). -/
@[expose] public def midpointBound (d : ℕ) :=
  ∀ X Y : Matrix (Fin d) (Fin d) ℂ, IsState X → IsState Y →
    (X-Y).traceNorm^2/8 ≤ S ((1/2:ℝ) • X + (1/2:ℝ) • Y) - (S X + S Y)/2

/-- Equation (22) on any convex consistency set containing the true state.
The density constraints may be included in the set. -/
public theorem certificate (h : midpointBound d) {K : Set M} (hc : Convex ℝ K)
    {ρ σ : M} (hr : IsState ρ) (hs : IsState σ) (hx : ρ ∈ K) (hy : σ ∈ K)
    (hm : ∀ X ∈ K, S X ≤ S σ) :
    (ρ-σ).traceNorm^2/8 ≤ S σ-S ρ := by
  have hz := hm _ (hc hx hy (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num)
    (by norm_num))
  linarith [h ρ σ hr hs,hm _ hx]

omit [Fintype ι] in
private theorem max_unique (h : midpointBound d) (A : ι → M)
    {ρ σ : M} (hr : IsState ρ) (hs : σ ∈ fiber A ρ)
    (hm : ∀ X ∈ fiber A ρ, S X ≤ S σ) (he : S σ ≤ S ρ) : σ=ρ := by
  have hmid : (1/2:ℝ) • ρ + (1/2:ℝ) • σ ∈ fiber A ρ := by
    constructor
    · simpa only [show (1:ℝ)-1/2=1/2 by norm_num] using
        state_convex (p:=1/2) (by norm_num) (by norm_num) hr hs.1
    intro i
    rw [mul_add,Matrix.mul_smul,Matrix.mul_smul,trace_add,trace_smul,trace_smul,
      hs.2,← add_smul,add_halves,one_smul]
  have hz : (ρ-σ).traceNorm = 0 := by
    nlinarith [hm _ hmid,h ρ σ hr hs.1]
  exact (sub_eq_zero.mp ((traceNorm_zero_iff _).mp hz)).symm

/-- Equations (8)–(10). The shifted energy is positive semidefinite,
and the target has zero shifted expectation. -/
public theorem ground_support (A : ι → M) (e : ℝ) {ρ X : M}
    (hr : IsState ρ) (hx : X ∈ fiber A ρ)
    (hp : ((∑ i, A i) - e • (1:M)).PosSemidef)
    (hg : (((∑ i, A i) - e • (1:M))*ρ).trace = 0) :
    ((∑ i, A i) - e • (1:M))*X = 0 := by
  apply FirstOrder10.posSemidef_mul_eq_zero_of_trace_re_eq_zero hp hx.1.1
  simp only [sub_mul,Matrix.smul_mul,Finset.sum_mul,trace_sub,trace_smul,trace_sum,hx.2,
    one_mul,hr.2,hx.1.2] at hg ⊢
  rw [hg,Complex.zero_re]

/-- With a one-dimensional ground space, the reconstructed matrix is
the ground ray itself. No entropy premise is needed. -/
public theorem unique_ground (A : ι → M) (e : ℝ) (v : Fin d → ℂ) {X : M}
    (hr : IsState (vecMulVec v (star v))) (hx : X ∈ fiber A (vecMulVec v (star v)))
    (hp : ((∑ i, A i) - e • (1:M)).PosSemidef)
    (hg : (((∑ i, A i) - e • (1:M))*vecMulVec v (star v)).trace = 0)
    (hk : ∀ u, ((∑ i, A i) - e • (1:M)) *ᵥ u = 0 → vecMulVec v (star v) *ᵥ u = u) :
    X = vecMulVec v (star v) := by
  have ha := ground_support A e hr hx hp hg
  let P := vecMulVec v (star v)
  have hl : P*X=X := by
    ext i j
    have hh := hk (X *ᵥ Pi.single j 1) (by rw [mulVec_mulVec,ha,zero_mulVec])
    rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hh
    exact congrFun hh i
  have he : X*P=X := by
    have h := congrArg Matrix.conjTranspose hl
    rw [conjTranspose_mul,hr.1.isHermitian.eq,hx.1.1.isHermitian.eq] at h
    exact h
  have ht : star v ⬝ᵥ X *ᵥ v = 1 := by
    have h := congrArg Matrix.trace he
    rw [show P = _ from rfl,mul_vecMulVec,trace_vecMulVec,dotProduct_comm,hx.1.2] at h
    exact h
  calc
    X = P*(X*P) := by rw [he,hl]
    _ = _ := by unfold P;rw [mul_vecMulVec,vecMulVec_mul_vecMulVec,ht,one_smul]

/-- Equations (11)–(15) for the full quantum exponential with arbitrary
real coefficients on Hermitian terms, including −1/T. -/
public theorem thermal_unique (h : midpointBound d) (hd : 0<d)
    (A : ι → M) (ha : ∀ i, (A i).IsHermitian) (a : ι → ℝ)
    (hh : (∑ i, (a i:ℂ) • A i).IsHermitian) :
    let G := IncompVerif12.gibbsState (∑ i, (a i:ℂ) • A i) hh
    IsState G ∧ ∀ σ ∈ fiber A G, (∀ X ∈ fiber A G, S X ≤ S σ) → σ=G := by
  intro G
  obtain ⟨hg,hmax⟩ := IncompVerif12.fullRank_mlme_gibbs_optimal hd ha a
  have hr : IsState G := hg.2
  refine ⟨hr,fun σ hs hm => max_unique h A hr hs hm ?_⟩
  rw [S,S,dite_eq_left hs.1.1.isHermitian,dite_eq_left hr.1.isHermitian]
  exact hmax σ ⟨hs.1.1.isHermitian,hs.1⟩ fun j => by
    unfold IncompVerif12.pomProb
    rw [trace_mul_comm,hs.2,trace_mul_comm]

private lemma total {X : M} (hx : IsState X) : ∑ i, hx.1.isHermitian.eigenvalues i = 1 := by
  apply Complex.ofReal_injective
  simpa [hx.2,Complex.ofReal_sum] using hx.1.isHermitian.trace_eq_sum_eigenvalues.symm

private lemma rank_entropy {X : M} (hx : IsState X) : S X ≤ Real.log X.rank := by
  let a := hx.1.isHermitian.eigenvalues
  let s := fun i => a i ≠ 0
  have h0 (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ i : {i // s i}, f (a i.val) = ∑ i, f (a i) := by
    rw [← Fintype.sum_subtype_add_sum_subtype s (fun i => f (a i))]
    symm
    apply add_eq_left.mpr
    exact sum_eq_zero fun i _ => by rw [not_ne_iff.mp i.property,hf]
  have hm : ∑ i : {i // s i}, a i.val = 1 := (h0 id rfl).trans (total hx)
  have : Nonempty {i // s i} := by
    by_contra! he
    simp at hm
  have ht := MaxEntVar13.entropy_le_log_card (fun i : {i // s i} => a i.val)
    (fun i => lt_of_le_of_ne (hx.1.eigenvalues_nonneg i.val) (Ne.symm i.property)) hm
  unfold MaxEntVar13.entropy at ht
  rw [h0 (fun x => x*Real.log x) (by simp)] at ht
  rw [S,dite_eq_left hx.1.isHermitian,hx.1.isHermitian.rank_eq_card_non_zero_eigs]
  exact ht

private lemma uniform_entropy {P ρ : M} (hr : IsState ρ)
    (hp : P*ρ=ρ) (he : ρ=(P.rank:ℂ)⁻¹ • P) : S ρ = Real.log P.rank := by
  let a := hr.1.isHermitian.eigenvalues
  have h (i : Fin d) : a i * Real.log (a i) = a i * (-Real.log P.rank) := by
    by_cases hi : a i = 0
    · simp [hi]
    let v := (hr.1.isHermitian.eigenvectorBasis i).ofLp
    have hv : v ≠ 0 := by
      intro h
      have hm : hr.1.isHermitian.eigenvectorBasis i = 0 := by ext j;exact congrFun h j
      have hn := hr.1.isHermitian.eigenvectorBasis.orthonormal.1 i
      rw [hm,norm_zero] at hn;exact zero_ne_one hn
    have hw : ρ *ᵥ v = (a i:ℂ) • v := by
      rw [show v = _ from rfl,hr.1.isHermitian.mulVec_eigenvectorBasis]
      ext;simp [a,v,Complex.real_smul]
    have hz : (ρ*ρ) *ᵥ v = (P.rank:ℂ)⁻¹ • (ρ *ᵥ v) := by
      nth_rw 1 [he];rw [Matrix.smul_mul,hp,smul_mulVec]
    rw [← mulVec_mulVec,hw,mulVec_smul,hw] at hz
    have hn : (a i:ℂ) ≠ 0 := by exact_mod_cast hi
    have ha : (a i:ℂ) = (P.rank:ℂ)⁻¹ :=
      smul_left_injective ℂ (smul_ne_zero hn hv) hz
    have hv' : a i = (P.rank:ℝ)⁻¹ := by apply Complex.ofReal_injective;push_cast;exact ha
    rw [hv',Real.log_inv]
  rw [S,dite_eq_left hr.1.isHermitian]
  change -(∑ i, a i * Real.log (a i)) = _
  simp_rw [h,← sum_mul]
  rw [show ∑ i, a i = 1 from total hr,one_mul,neg_neg]

/-- A locally indistinguishable degenerate ground space. The target
mixture is assumed to reproduce the data. Its maximum entropy equals
the logarithm of the ground multiplicity. -/
public theorem degenerate (h : midpointBound d) (A : ι → M) (e : ℝ)
    (P ρ σ : M) (hr : IsState ρ) (he : ρ=(P.rank:ℂ)⁻¹ • P)
    (hp : ((∑ i, A i) - e • (1:M)).PosSemidef)
    (hg : ((∑ i, A i) - e • (1:M))*ρ = 0)
    (hk : ∀ u, ((∑ i, A i) - e • (1:M)) *ᵥ u = 0 → P *ᵥ u = u)
    (hs : σ ∈ fiber A ρ) (hm : ∀ X ∈ fiber A ρ, S X ≤ S σ) :
    σ=ρ ∧ S ρ=Real.log P.rank := by
  have hf (X : M) (ha : ((∑ i, A i) - e • (1:M))*X = 0) : P*X=X := by
    ext i j
    have hh := hk (X *ᵥ Pi.single j 1) (by rw [mulVec_mulVec,ha,zero_mulVec])
    rw [mulVec_mulVec,mulVec_single_one,mulVec_single_one] at hh
    exact congrFun hh i
  have hu := uniform_entropy hr (hf ρ hg) he
  refine ⟨max_unique h A hr hs hm ?_,hu⟩
  have hg' := ground_support A e hr hs hp (by rw [hg,trace_zero])
  have hi : σ.rank ≤ P.rank := by
    have hv := rank_mul_le_left P σ
    rwa [hf σ hg'] at hv
  have hne : σ.rank ≠ 0 := by
    have hk : ∃ i, hs.1.1.isHermitian.eigenvalues i ≠ 0 := by
      by_contra! hz
      have ht := total hs.1
      simp [hz] at ht
    rw [hs.1.1.isHermitian.rank_eq_card_non_zero_eigs]
    exact (Fintype.card_pos_iff.mpr (nonempty_subtype.mpr hk)).ne'
  rw [hu]
  exact (rank_entropy hs.1).trans (Real.log_le_log (by positivity) (by exact_mod_cast hi))

end
end QatlibQuantumMeasurement.Papers.LocalDataQST14
