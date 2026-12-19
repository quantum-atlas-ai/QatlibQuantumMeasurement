module

public import QatlibQuantumMeasurement.Papers.FidSuscQFI14.RootLimit
import Mathlib.Tactic.Linarith

/-!
# The spectral regularization (22)–(24) and Appendix A

The auxiliary full-rank state is held fixed as the parameters
vary. Its derivative is zero. The finite sum can be passed through
the limit one entry at a time.
-/

open Matrix Complex Filter Topology
open scoped MatrixOrder Matrix.Norms.L2Operator ComplexOrder

namespace QatlibQuantumMeasurement.Papers.BuresRank16
open FidSuscQFI14.Spectral

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

@[expose] public noncomputable def blend (p r : ι → ℝ) (ν : ℝ) (i : ι) :=
  (1-ν)*p i + ν*r i

/-- The regularized state in the common eigenbasis is strictly
positive for 0<ν<1 and has trace one. -/
public theorem full_rank_blend (p r : ι → ℝ) (hp : ∀ i, 0 ≤ p i) (hr : ∀ i, 0 < r i)
    (ht : ∑ i, p i = 1) (hs : ∑ i, r i = 1) {ν : ℝ} (hv : 0 < ν) (hu : ν < 1) :
    (base (blend p r ν)).PosDef ∧ (base (blend p r ν)).trace = 1 := by
  constructor
  · refine posDef_diagonal_iff.mpr fun i => ?_
    have h : 0 < blend p r ν i := add_pos_of_nonneg_of_pos
      (mul_nonneg (sub_nonneg.mpr hu.le) (hp i)) (mul_pos hv (hr i))
    exact (RCLike.ofReal_pos (K:=ℂ)).mpr h
  · simp [base,blend,trace_diagonal,Finset.sum_add_distrib,← Finset.mul_sum,
      ← ofReal_sum,ht,hs]

omit [DecidableEq ι] in
/-- Theorem 4. A zero-zero tangent entry stays zero for the entire
regularization. The Hessian correction is added after the limit. -/
public theorem blend_limit (p r : ι → ℝ) (A B : M)
    (ha : ∀ i j, p i+p j = 0 → A i j = 0) (c : ℝ) :
    let f := fun ν : ℝ => fisher (blend p r ν) (((1-ν:ℝ):ℂ) • A) (((1-ν:ℝ):ℂ) • B)
    Tendsto f (𝓝[>] 0) (𝓝 (fisher p A B)) ∧
      Tendsto (fun ν => f ν + c) (𝓝[>] 0) (𝓝 (fisher p A B + c)) := by
  intro f
  suffices h : Tendsto f (𝓝[>] 0) (𝓝 (fisher p A B)) from ⟨h,h.add_const c⟩
  unfold f fisher
  apply tendsto_finsetSum
  intro i _
  apply tendsto_finsetSum
  intro j _
  by_cases hz : p i+p j = 0
  · simp [Matrix.smul_apply,ha i j hz]
  have hd : ContinuousAt (fun ν : ℝ => blend p r ν i + blend p r ν j) 0 := by
    unfold blend
    fun_prop
  have hn : ContinuousAt (fun ν : ℝ =>
      2*((((1-ν:ℝ):ℂ)*A i j)*star (((1-ν:ℝ):ℂ)*B i j)).re) 0 := by fun_prop
  have he := (hn.div hd (by simpa [blend] using hz)).tendsto.mono_left
    (nhdsWithin_le_nhds (s:=Set.Ioi (0:ℝ)))
  simpa [Pi.div_def,Matrix.smul_apply,blend] using he

omit [DecidableEq ι] in
/-- Corollary 2 at a fixed matrix entry, using the coordinate limit
of Theorem 2. -/
public theorem discontinuity (H : ℝ → ℝ) (B : ι → ℝ) (h : ∑ i, B i ≠ 0)
    (ht : Tendsto H (𝓝[≠] 0) (𝓝 (H 0 + 2*∑ i, B i))) :
    ¬ContinuousAt H 0 := by
  intro hc
  have he := tendsto_nhds_unique ht (hc.tendsto.mono_left nhdsWithin_le_nhds)
  apply h
  linarith

/-- Appendix A. A purely linear displacement with zero diagonal in
the kernel has no kernel population term. Consequently both indices
of every surviving summand lie in the positive support. -/
public theorem linear_displacement {p : ι → ℝ} (hp : ∀ i, 0 ≤ p i) (ht : ∑ i, p i = 1)
    (ρ : ℝ → M) (A : M) (hr : ∀ t, (ρ t).PosSemidef) (hn : ∀ t, (ρ t).trace = 1)
    (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)))
    (ha : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 A))
    (hz : ∀ i, p i = 0 → ∀ᶠ t in 𝓝[≠] (0:ℝ), ρ t i i = 0) :
    Tendsto (fun t => 2*(1-(compressed p (ρ t)).trace.re)/t^2) (𝓝[≠] 0)
      (𝓝 (∑ i, if p i = 0 then 0 else
        ∑ j, if p j=0 then 0 else p j*normSq (A i j)/(p i+p j)^2)) := by
  have he := trace_limit hp ht hr hn hc ha (fun _ => 0) (by
    intro i hi
    apply tendsto_const_nhds.congr'
    filter_upwards [hz i hi] with t ht'
    simp [ht'])
  convert he using 2
  refine Finset.sum_congr rfl fun i _ => ?_
  split
  · rfl
  apply Finset.sum_congr rfl
  intro j _
  split
  · rename_i h
    simp [h]
  · rfl

end QatlibQuantumMeasurement.Papers.BuresRank16
