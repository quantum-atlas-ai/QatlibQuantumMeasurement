module

public import QatlibQuantumMeasurement.Papers.UDStability23.SecantGain
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FunProp

/-!
# Inertia of feasible differences

Nonnegativity on a hyperplane expresses the upper bound of one
negative direction. Allowing zero negative directions gives a closed
set. Unit trace excludes this endpoint for a nonzero difference.
-/

open Matrix Set
open scoped Matrix.Norms.Frobenius ComplexOrder

namespace QatlibQuantumMeasurement.Papers.UDStability23

noncomputable section

variable {n : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ
local notation "V" => EuclideanSpace ℂ n

/-- A form with at most one negative direction.
The witness vector describes a hyperplane on which the form is nonnegative. -/
@[expose] public def cap (X : M) : Prop :=
  ∃ a : V, ‖a‖=1 ∧ ∀ u : n → ℂ,
    let w := u - (star a.ofLp ⬝ᵥ u) • a.ofLp
    0 ≤ (star w ⬝ᵥ X *ᵥ w).re

/-- Directions K₂ (false) and K₁ (true) of Section V A. -/
@[expose] public def directions (udp : Bool) : Set M :=
  {X | X.IsHermitian ∧ ‖X‖=1 ∧ cap X ∧ ¬X.PosSemidef ∧
    (udp = true → cap (-X) ∧ ¬(-X).PosSemidef)}

@[expose] public def pure (X : M) :=
  ∃ a : V, ‖a‖=1 ∧ X = vecMulVec a.ofLp (star a.ofLp)

@[expose] public def feasible (udp : Bool) : Set M :=
  {X | X.PosSemidef ∧ X.trace=1 ∧ (udp = true → pure X)}

private lemma closed_cap : IsClosed {X : M | cap X} := by
  let S := Metric.sphere (0:V) 1
  have : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_sphere _ _)
  let w (p : M × S) (u : n → ℂ) :=
    u - (star p.2.val.ofLp ⬝ᵥ u) • p.2.val.ofLp
  let B := ⋂ u, {p : M × S | 0 ≤ (star (w p u) ⬝ᵥ p.1 *ᵥ w p u).re}
  have hc : IsClosed B := by
    refine isClosed_iInter fun u => isClosed_le continuous_const ?_
    simp only [w,dotProduct,Matrix.mulVec,Pi.star_apply]
    fun_prop
  have he : {X : M | cap X} = Prod.fst '' B := by
    ext X
    constructor
    · rintro ⟨a,ha,h⟩
      exact ⟨⟨X,⟨a,by simpa [S,Metric.mem_sphere]⟩⟩,mem_iInter.mpr h,rfl⟩
    · rintro ⟨⟨X,⟨a,ha⟩⟩,h,rfl⟩
      exact ⟨a,by simpa [S,Metric.mem_sphere] using ha,mem_iInter.mp h⟩
  rw [he]
  exact isClosedMap_fst_of_compactSpace B hc

private lemma unit (a : V) (ha : ‖a‖=1) : star a.ofLp ⬝ᵥ a.ofLp = 1 := by
  rw [dotProduct_comm,← EuclideanSpace.inner_eq_star_dotProduct,inner_self_eq_norm_sq_to_K,ha]
  simp

private lemma one_side {X Y : M} (hy : Y.PosSemidef) (hx : pure X)
    (t : ℝ) (ht : 0 ≤ t) :
    cap (t • (Y-X)) := by
  obtain ⟨a,ha,rfl⟩ := hx
  refine ⟨a,ha,fun u => ?_⟩
  let w := u - (star a.ofLp ⬝ᵥ u) • a.ofLp
  have hz : star a.ofLp ⬝ᵥ w = 0 := by
    rw [show w = _ from rfl,dotProduct_sub,dotProduct_smul,unit _ ha,smul_eq_mul,mul_one,sub_self]
  change 0 ≤ (star w ⬝ᵥ (t • (Y-vecMulVec a.ofLp (star a.ofLp))) *ᵥ w).re
  rw [smul_mulVec,sub_mulVec,vecMulVec_mulVec,hz,MulOpposite.op_zero,zero_smul,sub_zero,
    dotProduct_smul,Complex.smul_re,smul_eq_mul]
  exact mul_nonneg ht (Complex.nonneg_iff.mp (hy.dotProduct_mulVec_nonneg w)).1

/-- Section V A, the inclusion used in Theorem 2. -/
public theorem secant_inclusion {X : M} (hx : pure X)
    (hs : X.PosSemidef ∧ X.trace=1) (udp : Bool) :
    secants (feasible udp) X ⊆ directions udp := by
  rintro Z hz
  have hn := secant_norm hz
  obtain ⟨Y,⟨hy,ht,hp⟩,_,rfl⟩ := hz
  have h0 : (‖Y-X‖⁻¹ • (Y-X)).trace = 0 := by rw [trace_smul,trace_sub,ht,hs.2,sub_self,smul_zero]
  have h1 : ¬(‖Y-X‖⁻¹ • (Y-X)).PosSemidef := by
    intro h;rw [h.trace_eq_zero_iff.mp h0,norm_zero] at hn;exact zero_ne_one hn
  have h2 : ¬(-(‖Y-X‖⁻¹ • (Y-X))).PosSemidef := by
    intro h
    have hb := h.trace_eq_zero_iff.mp (by rw [trace_neg,h0,neg_zero])
    exact h1 ((neg_eq_zero.mp hb).symm ▸ Matrix.PosSemidef.zero)
  refine ⟨(hy.isHermitian.sub hs.1.isHermitian).smul (by simp [IsSelfAdjoint]),
    hn,one_side hy hx _ (by positivity),h1,fun h => ⟨?_,h2⟩⟩
  rw [← smul_neg,neg_sub]
  exact one_side hs.1 (hp h) _ (by positivity)


private lemma no_pair {X : M} (hx : cap X) (u v : n → ℂ)
    (hu : (star u ⬝ᵥ X *ᵥ u).re < 0) (hv : (star v ⬝ᵥ X *ᵥ v).re < 0)
    (huv : star u ⬝ᵥ X *ᵥ v = 0) (hvu : star v ⬝ᵥ X *ᵥ u = 0) : False := by
  obtain ⟨a,_,ha⟩ := hx
  have h (w : n → ℂ) (hw : star a.ofLp ⬝ᵥ w = 0) :
      0 ≤ (star w ⬝ᵥ X *ᵥ w).re := by simpa only [hw,zero_smul,sub_zero] using ha w
  have hn : star a.ofLp ⬝ᵥ v ≠ 0 := fun hv' => hv.not_ge (h v hv')
  let c := (star a.ofLp ⬝ᵥ u) / (star a.ofLp ⬝ᵥ v)
  have hz : star a.ofLp ⬝ᵥ (u - c • v) = 0 := by
    rw [dotProduct_sub,dotProduct_smul,smul_eq_mul,div_mul_cancel₀ _ hn,sub_self]
  have hp := h _ hz
  simp only [mulVec_sub,mulVec_smul,star_sub,star_smul,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,huv,hvu,zero_sub,smul_eq_mul,mul_zero,sub_zero,
    mul_neg,sub_neg_eq_add,← mul_assoc] at hp
  rw [Complex.star_def,Complex.mul_conj,Complex.add_re,Complex.re_ofReal_mul] at hp
  exact hu.not_ge
    (le_trans hp (add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos
      (Complex.normSq_nonneg _) hv.le)))

variable [DecidableEq n]

private lemma orth {X : M} (hx : X.IsHermitian) (i j : n) :
    star (hx.eigenvectorBasis i).ofLp ⬝ᵥ X *ᵥ (hx.eigenvectorBasis j).ofLp =
      hx.eigenvalues j • (if i=j then (1:ℂ) else 0) := by
  rw [hx.mulVec_eigenvectorBasis,dotProduct_smul,dotProduct_comm,
    ← EuclideanSpace.inner_eq_star_dotProduct,orthonormal_iff_ite.mp hx.eigenvectorBasis.orthonormal]

private lemma atMost {X : M} (hh : X.IsHermitian) (hx : cap X) (i j : n)
    (hi : hh.eigenvalues i < 0) (hj : hh.eigenvalues j < 0) : i=j := by
  by_contra h
  exact no_pair hx (hh.eigenvectorBasis i).ofLp (hh.eigenvectorBasis j).ofLp
    (by rw [orth hh];simpa using hi)
    (by rw [orth hh];simpa using hj)
    (by rw [orth hh];simp [h]) (by rw [orth hh];simp [Ne.symm h])

private lemma unique_neg {X : M} (hh : X.IsHermitian) (hx : cap X) (hn : ¬X.PosSemidef) :
    ∃! i, hh.eigenvalues i < 0 := by
  rw [hh.posSemidef_iff_eigenvalues_nonneg,Pi.le_def] at hn
  push Not at hn
  obtain ⟨i,hi⟩ := hn
  exact ⟨i,hi,fun j hj => atMost hh hx _ _ hj hi⟩

/-- The spectral count in the inclusion below (5). Positive eigenvalues
of X are counted as negative ones of −X. -/
public theorem inertia {udp : Bool} {X : M} (h : X ∈ directions udp) :
    (∃! i, h.1.eigenvalues i < 0) ∧
    (udp = true → ∃! i, h.1.neg.eigenvalues i < 0) :=
  ⟨unique_neg h.1 h.2.2.1 h.2.2.2.1,fun hp =>
    unique_neg h.1.neg (h.2.2.2.2 hp).1 (h.2.2.2.2 hp).2⟩

/-- The spectral kernel criteria quoted in Section II from [24,30].
A UDP kernel excludes inertia bounded by (1,1). A UDA kernel already
excludes one or fewer negative eigenvalues. -/
@[expose] public def kernelTest {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : M →ₗ[ℝ] F) (udp : Bool) :=
  ∀ X : M, ∀ h : X.IsHermitian, X ≠ 0 → A X = 0 →
    (∃ i j, i ≠ j ∧ h.eigenvalues i < 0 ∧ h.eigenvalues j < 0) ∨
    (udp = true ∧ ∃ i j, i ≠ j ∧ h.neg.eigenvalues i < 0 ∧ h.neg.eigenvalues j < 0)

/-- The response infimum is positive. We minimize first on the compact
enlargement that includes semidefinite endpoints. -/
public theorem positive_gain {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : M →ₗ[ℝ] F) (udp : Bool) (ht : kernelTest A udp) (hne : (directions (n:=n) udp).Nonempty) :
    0 < gain A (directions udp) := by
  let K := {X : M | X.IsHermitian ∧ ‖X‖=1 ∧ cap X ∧ (udp = true → cap (-X))}
  have hsub : directions udp ⊆ K :=
    fun _ h => ⟨h.1,h.2.1,h.2.2.1,fun hp => (h.2.2.2.2 hp).1⟩
  have hc : IsCompact K := by
    have hh : IsClosed {X : M | X.IsHermitian} := by
      change IsClosed {X : M | Xᴴ=X}
      exact isClosed_eq (by fun_prop) continuous_id
    have hu : IsClosed {X : M | udp = true → cap (-X)} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun _ => closed_cap.preimage continuous_neg
    apply (isCompact_sphere (0:M) 1).of_isClosed_subset
    · exact hh.inter ((isClosed_eq continuous_norm continuous_const).inter (closed_cap.inter hu))
    · intro x hx;simpa [Metric.mem_sphere] using hx.2.1
  obtain ⟨x,hx,hm⟩ := hc.exists_isMinOn (hne.mono hsub) A.continuous_of_finiteDimensional.norm.continuousOn
  have hnx : x ≠ 0 := by intro h;have h1 := hx.2.1;rw [h,norm_zero] at h1;exact zero_ne_one h1
  have ha : A x ≠ 0 := by
    intro h
    rcases ht x hx.1 hnx h with ⟨i,j,hn,hi,hj⟩ | ⟨hp,i,j,hn,hi,hj⟩
    · exact hn (atMost hx.1 hx.2.2.1 i j hi hj)
    · exact hn (atMost hx.1.neg (hx.2.2.2 hp) i j hi hj)
  refine (norm_pos_iff.mpr ha).trans_le (le_csInf (hne.image _) ?_)
  rintro _ ⟨y,hy,rfl⟩
  exact hm (hsub hy)

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Theorem 1, uniformly over all pure targets. The strict perturbation
test is imposed on the Hermitian unit sphere. -/
public theorem persistence (A : M →ₗ[ℝ] F) (udp : Bool) (ht : kernelTest A udp) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ B : M →ₗ[ℝ] F,
      (∀ Z : M, Z.IsHermitian → ‖Z‖=1 → ‖A Z - B Z‖ < ε) →
      ∀ X Y : M, pure X → X.PosSemidef ∧ X.trace=1 → Y ∈ feasible udp →
        B Y = B X → Y = X := by
  by_cases h : (directions (n:=n) udp).Nonempty
  · have hp := positive_gain A udp ht h
    refine ⟨gain A (directions udp)/2,by positivity,fun B he X Y hx hs hy hb => ?_⟩
    exact stable_unique A B (secant_inclusion hx hs udp) (half_lt_self hp)
      (fun z hz => (he z hz.1 hz.2.1).le) hy hb
  · refine ⟨1,one_pos,fun _ _ X Y hx hs hy _ => ?_⟩
    by_contra hn
    exact h ⟨_,secant_inclusion hx hs udp ⟨Y,hy,hn,rfl⟩⟩

/-- Theorem 2 with nonzero observed error plus residual. The admissible
competitor need not be the global minimizer of (4). -/
public theorem recovery (A : M →ₗ[ℝ] F) (udp : Bool) (ht : kernelTest A udp)
    {X Y : M} (hx : pure X) (hs : X.PosSemidef ∧ X.trace=1) (hy : Y ∈ feasible udp)
    (b : F) (hp : 0 < ‖A Y-b‖+‖b-A X‖) :
    ‖Y-X‖/(‖A Y-b‖+‖b-A X‖) ≤ (gain A (directions udp))⁻¹ := by
  by_cases h : Y=X
  · rw [h,sub_self,norm_zero,zero_div]
    by_cases hn : (directions (n:=n) udp).Nonempty
    · exact inv_nonneg.mpr (positive_gain A udp ht hn).le
    · rw [gain,Set.not_nonempty_iff_eq_empty.mp hn,Set.image_empty,Real.sInf_empty,_root_.inv_zero]
  have hc := secant_inclusion hx hs udp
  have hn : (directions (n:=n) udp).Nonempty := ⟨_,hc ⟨Y,hy,h,rfl⟩⟩
  have hg := positive_gain A udp ht hn
  rw [div_le_iff₀ hp,mul_comm,← div_eq_mul_inv]
  exact recovery_bound A hc hg hy b

private lemma from_spectrum {X : M} (hh : X.IsHermitian) (h : ∃! i, hh.eigenvalues i < 0) :
    cap X ∧ ¬X.PosSemidef := by
  obtain ⟨i,hi,hu⟩ := h
  let a := hh.eigenvectorBasis i
  have ha : ‖a‖=1 := hh.eigenvectorBasis.orthonormal.1 i
  refine ⟨⟨a,ha,fun u => ?_⟩,fun hp => hi.not_ge (hp.eigenvalues_nonneg i)⟩
  let U : M := hh.eigenvectorUnitary
  let w := u - (star a.ofLp ⬝ᵥ u) • a.ofLp
  have hw : (Uᴴ *ᵥ w) i = 0 := by
    have he : Uᴴ i = star a.ofLp := by
      funext k;exact congrArg star (hh.eigenvectorUnitary_apply k i)
    rw [Matrix.mulVec,he,show w = _ from rfl,dotProduct_sub,dotProduct_smul,unit _ ha,
      smul_eq_mul,mul_one,sub_self]
  let D := diagonal (fun j => (hh.eigenvalues j : ℂ))
  have hd : X = U * D * Uᴴ := hh.spectral_theorem
  change 0 ≤ (star w ⬝ᵥ X *ᵥ w).re
  have he : star w ⬝ᵥ X *ᵥ w = star (Uᴴ *ᵥ w) ⬝ᵥ D *ᵥ (Uᴴ *ᵥ w) := by
    rw [hd,← mulVec_mulVec,← mulVec_mulVec,dotProduct_mulVec,star_mulVec,conjTranspose_conjTranspose]
  rw [he,dotProduct,Complex.re_sum]
  refine Finset.sum_nonneg fun j _ => ?_
  by_cases hj : j=i
  · subst j;simp [hw]
  have hn : 0 ≤ hh.eigenvalues j := not_lt.mp (fun h => hj (hu j h))
  simp only [Pi.star_apply,D,Matrix.mulVec_diagonal]
  rw [mul_left_comm,Complex.re_ofReal_mul]
  exact mul_nonneg hn (by rw [mul_comm,Complex.star_def,Complex.mul_conj,Complex.ofReal_re];exact Complex.normSq_nonneg _)

/-- The direction set is exactly the one specified by the eigenvalue
counts, including eigenvalue multiplicity. -/
public theorem spectral_iff {udp : Bool} {X : M} (hh : X.IsHermitian) (hn : ‖X‖=1) :
    X ∈ directions udp ↔ (∃! i, hh.eigenvalues i < 0) ∧
      (udp = true → ∃! i, hh.neg.eigenvalues i < 0) :=
  ⟨fun h => inertia h,fun h => ⟨hh,hn,(from_spectrum hh h.1).1,(from_spectrum hh h.1).2,
    fun ht => from_spectrum hh.neg (h.2 ht)⟩⟩

end
end QatlibQuantumMeasurement.Papers.UDStability23
