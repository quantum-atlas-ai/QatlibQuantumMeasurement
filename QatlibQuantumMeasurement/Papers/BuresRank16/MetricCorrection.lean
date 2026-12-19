module

public import QatlibQuantumMeasurement.Papers.FidSuscQFI14.Susceptibility
import Mathlib.Analysis.Matrix.Order
import Mathlib.Tactic.Module

/-!
# Hessian correction in Theorem 1 and Corollary 1

The hypotheses specify the spectral Taylor data along a line, in
the eigenbasis at the base point. The Bures coefficient is taken
from the actual compressed positive root. Symmetric quadratic forms
then determine all mixed entries by polarization.
-/

open Matrix Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.BuresRank16

open FidSuscQFI14.Spectral

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J]
local notation "M" => Matrix ι ι ℂ
local notation "F" => Matrix J J ℝ

@[expose] public noncomputable def quad (H : F) (v : J → ℝ) := v ⬝ᵥ H *ᵥ v

/-- Spectral hypotheses for one parameter displacement. The scalar
c is the second derivative on each initially vanishing branch. -/
@[expose] public def Expansion (p c : ι → ℝ) (ρ : ℝ → M) (A : M) : Prop :=
  (∀ t, (ρ t).PosSemidef) ∧ (∀ t, (ρ t).trace = 1) ∧
  Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)) ∧
  Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 A) ∧ A.IsHermitian ∧
  ∃ (a : ι → ℝ) (U : M) (w : ℝ → ι → ℝ) (V : ℝ → M), A = tangent p a U ∧
    (∀ t i, (ρ t i i).re = ∑ j, w t j*Complex.normSq (V t i j)) ∧
    (∀ j, Tendsto (fun t => w t j) (𝓝[≠] 0) (𝓝 (p j))) ∧
    (∀ i, Tendsto (fun t => V t i i) (𝓝[≠] 0) (𝓝 1)) ∧
    (∀ i j, i ≠ j → Tendsto (fun t => V t i j / (t:ℂ)) (𝓝[≠] 0) (𝓝 (U i j))) ∧
    ∀ i, p i = 0 → Tendsto (fun t => w t i / t^2) (𝓝[≠] 0) (𝓝 (c i / 2))

/-- Four times the Bures metric along a line, with the correction
from the eigenvalues opening at second order. -/
public theorem line_limit {p c : ι → ℝ} {ρ : ℝ → M} {A : M}
    (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1) (he : Expansion p c ρ A) :
    Tendsto (fun t => 4*(2*(1-(compressed p (ρ t)).trace.re)/t^2)) (𝓝[≠] 0)
      (𝓝 (fisher p A A + 2*∑ i, if p i = 0 then c i else 0)) := by
  obtain ⟨hr,ht,hc,ha,hh,a,U,w,V,rfl,hdiag,hw,hv,hu,hq⟩ := he
  have hs := (spectral_loss (q:=fun i => c i/2) h hp hr ht hc ha hh hdiag hw hv hu hq).const_mul 4
  convert hs using 2
  have heq : ∑ i, (if p i = 0 then c i/2 else 0) =
      (∑ i, if p i = 0 then c i else 0)/2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    split <;> simp
  rw [heq]
  ring

private theorem quad_unique {H K : F} (hh : H.IsSymm) (hk : K.IsSymm)
    (h : ∀ v : J → ℝ, quad H v = quad K v) : H = K := by
  ext i j
  have hd (i : J) : H i i = K i i := by
    simpa [quad] using h (Pi.single i 1)
  have he := h (Pi.single i 1 + Pi.single j 1)
  simp only [quad,mulVec_add,add_dotProduct,dotProduct_add,single_one_dotProduct,
    mulVec_single_one,Matrix.col_apply] at he
  linarith [hh.apply i j,hk.apply i j,hd i,hd j]

omit [DecidableEq ι] [DecidableEq J] in
private theorem qsum (p : ι → ℝ) (H : F) (B : ι → F) (v : J → ℝ) :
    quad (H + (2:ℝ) • (∑ i, if p i = 0 then B i else 0)) v =
      quad H v + 2*(∑ i, if p i = 0 then quad (B i) v else 0) := by
  simp only [quad,add_mulVec,smul_mulVec,Matrix.sum_mulVec,dotProduct_add,dotProduct_smul,
    dotProduct_sum,smul_eq_mul]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  split <;> simp

/-- Theorem 1 for spectral expansions along all parameter directions.
H and G are specified separately by their SLD and Bures definitions. -/
public theorem metric_correction {p : ι → ℝ} (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (H G : F) (B : ι → F) (hH : H.IsSymm) (hG : G.IsSymm) (hB : ∀ i, (B i).IsSymm)
    (ρ : (J → ℝ) → ℝ → M) (A : (J → ℝ) → M)
    (he : ∀ v, Expansion p (fun i => quad (B i) v) (ρ v) (A v))
    (hf : ∀ v, quad H v = fisher p (A v) (A v))
    (hg : ∀ v, Tendsto (fun t => 4*(2*(1-(compressed p (ρ v t)).trace.re)/t^2))
      (𝓝[≠] 0) (𝓝 (quad G v))) :
    G = H + (2:ℝ) • (∑ i, if p i = 0 then B i else 0) := by
  apply quad_unique hG
  · unfold Matrix.IsSymm at *
    rw [transpose_add,hH,transpose_smul,transpose_sum]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    split
    · exact hB _
    · simp
  · intro v
    rw [qsum,hf]
    exact tendsto_nhds_unique (hg v) (line_limit h hp (he v))

omit [DecidableEq ι] [Fintype J] [DecidableEq J] in
/-- Corollary 1. Each Hessian at a vanishing population is positive
semidefinite. Equality requires all of these contributions to vanish. -/
public theorem dominance (p : ι → ℝ) (H G : F) (B : ι → F)
    (hb : ∀ i, p i=0 → (B i).PosSemidef)
    (he : G = H + (2:ℝ) • (∑ i, if p i = 0 then B i else 0)) :
    (G-H).PosSemidef ∧ (G = H ↔ ∀ i, p i = 0 → B i = 0) := by
  have hn (i : ι) (_ : i ∈ Finset.univ) : (0:F) ≤ if p i = 0 then B i else 0 := by
    split
    · exact (hb i (by assumption)).nonneg
    · exact le_rfl
  rw [he,add_sub_cancel_left,add_eq_left]
  refine ⟨(nonneg_iff_posSemidef.mp (Finset.sum_nonneg hn)).smul (by norm_num : (0:ℝ) ≤ 2),?_⟩
  rw [smul_eq_zero,or_iff_right (by norm_num : (2:ℝ) ≠ 0),
    Finset.sum_eq_zero_iff_of_nonneg hn]
  simp

end QatlibQuantumMeasurement.Papers.BuresRank16
