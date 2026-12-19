module

public import QatlibQuantumMeasurement.Papers.FidSuscQFI14.RootLimit
public import QatlibQuantumMeasurement.Papers.BuresRank16.MainResults.RankChange
import Mathlib.Tactic.FieldSimp

/-!
# Root fidelity and scalar SLD information

The spectral data are the frame overlaps in the base eigenbasis.
For a fixed-rank path the zero modes remain zero and (21) follows.
If an eigenvalue opens quadratically there is an extra term. The
two-level example in arXiv:1612.04581v2 tests the latter boundary.
-/

open Matrix Complex Filter Topology
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι ℂ

private def part (p : ι → ℝ) (A : M) (i : ι) :=
  ∑ j, p j * normSq (A i j)/(p i+p j)^2

omit [DecidableEq ι] in
private lemma half_info (p : ι → ℝ) (A : M) (hh : A.IsHermitian) :
    ∑ i, part p A i = fisher p A A / 4 := by
  let f := fun i j => p j * normSq (A i j)/(p i+p j)^2
  have hswap : (∑ i, ∑ j, f i j) = ∑ i, ∑ j, f j i := Finset.sum_comm
  have he (i j : ι) :
      2 * (f i j + f j i) = 2*(A i j*star (A i j)).re/(p i+p j) := by
    unfold f
    rw [← hh.apply j i, star_def,normSq_conj,mul_conj,ofReal_re,add_comm (p j)]
    by_cases hz : p i + p j = 0
    · simp [hz]
    field_simp
    ring
  have ht : 2*((∑ i, ∑ j, f i j)+(∑ i, ∑ j, f j i)) = fisher p A A := by
    unfold fisher
    simp_rw [← he]
    simp only [← Finset.mul_sum,Finset.sum_add_distrib]
  change (∑ i, ∑ j, f i j) = _
  linarith

private lemma moving_kernel {p a : ι → ℝ} {U : M} {q : ι → ℝ}
    {ρ V : ℝ → M} {w : ℝ → ι → ℝ}
    (hdiag : ∀ t i, (ρ t i i).re = ∑ j, w t j*normSq (V t i j))
    (hw : ∀ j, Tendsto (fun t => w t j) (𝓝[≠] 0) (𝓝 (p j)))
    (hv : ∀ i, Tendsto (fun t => V t i i) (𝓝[≠] 0) (𝓝 1))
    (hu : ∀ i j, i ≠ j → Tendsto (fun t => V t i j / (t:ℂ)) (𝓝[≠] 0) (𝓝 (U i j)))
    (hq : ∀ i, p i = 0 → Tendsto (fun t => w t i / t^2) (𝓝[≠] 0) (𝓝 (q i)))
    (i : ι) (hi : p i = 0) :
    Tendsto (fun t : ℝ => (ρ t i i).re / t^2) (𝓝[≠] 0)
      (𝓝 (part p (tangent p a U) i + q i)) := by
  let f := fun j => p j * normSq (tangent p a U i j)/(p i+p j)^2
  have hs : part p (tangent p a U) i + q i =
      ∑ j, (f j + if i=j then q i else 0) := by
    simp [part,f,Finset.sum_add_distrib]
  rw [hs]
  simp_rw [hdiag,Finset.sum_div]
  apply tendsto_finsetSum
  intro j _
  by_cases hij : i = j
  · subst j
    have he := (hq i hi).mul (continuous_normSq.continuousAt.tendsto.comp (hv i))
    simpa [f,hi,Function.comp_def,div_mul_eq_mul_div] using he
  · have he := (hw j).mul (continuous_normSq.continuousAt.tendsto.comp (hu i j hij))
    have hf : f j = p j * normSq (U i j) := by
      simp only [f,hi,tangent,of_apply,ite_eq_right hij,sub_zero,zero_add,map_mul,normSq_ofReal]
      by_cases hj : p j = 0
      · simp [hj]
      field_simp
    rw [hf,ite_eq_right hij,add_zero]
    simpa only [Function.comp_def,normSq_div,normSq_ofReal,sq,mul_div_assoc] using he

/-- Second-order trace formula in the spectral coordinates of (10).
Here qᵢ is half the second derivative of the eigenvalue at a zero.
The frame is expressed by its overlaps V in the base eigenbasis. -/
public theorem spectral_loss {p a : ι → ℝ} {U : M} {q : ι → ℝ}
    {ρ V : ℝ → M} {w : ℝ → ι → ℝ}
    (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hr : ∀ t, (ρ t).PosSemidef) (ht : ∀ t, (ρ t).trace = 1)
    (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)))
    (ha : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 (tangent p a U)))
    (hh : (tangent p a U).IsHermitian)
    (hdiag : ∀ t i, (ρ t i i).re = ∑ j, w t j*normSq (V t i j))
    (hw : ∀ j, Tendsto (fun t => w t j) (𝓝[≠] 0) (𝓝 (p j)))
    (hv : ∀ i, Tendsto (fun t => V t i i) (𝓝[≠] 0) (𝓝 1))
    (hu : ∀ i j, i ≠ j → Tendsto (fun t => V t i j / (t:ℂ)) (𝓝[≠] 0) (𝓝 (U i j)))
    (hq : ∀ i, p i = 0 → Tendsto (fun t => w t i / t^2) (𝓝[≠] 0) (𝓝 (q i))) :
    Tendsto (fun t => 2*(1-(compressed p (ρ t)).trace.re)/t^2) (𝓝[≠] 0)
      (𝓝 (fisher p (tangent p a U) (tangent p a U)/4 +
        ∑ i, if p i = 0 then q i else 0)) := by
  rw [← half_info _ _ hh,← Finset.sum_add_distrib]
  have he (i : ι) : part p (tangent p a U) i + (if p i = 0 then q i else 0) =
      if p i = 0 then part p (tangent p a U) i + q i else part p (tangent p a U) i := by
    split <;> simp
  simp_rw [he]
  exact trace_limit h hp hr ht hc ha _ (moving_kernel hdiag hw hv hu hq)


/-- Equations (8)–(9) and (21) on a path of fixed rank. The first
trace coefficient vanishes and the second gives the SLD metric. -/
public theorem fixed_rank {p a : ι → ℝ} {U L : M} {ρ V : ℝ → M} {w : ℝ → ι → ℝ}
    (h : ∀ i, 0 ≤ p i) (hp : ∑ i, p i = 1)
    (hr : ∀ t, (ρ t).PosSemidef) (ht : ∀ t, (ρ t).trace = 1)
    (hc : Tendsto ρ (𝓝[≠] 0) (𝓝 (base p)))
    (ha : Tendsto (fun t : ℝ => (t:ℂ)⁻¹ • (ρ t-base p)) (𝓝[≠] 0) (𝓝 (tangent p a U)))
    (hh : (tangent p a U).IsHermitian) (hl : solves p (tangent p a U) L)
    (hdiag : ∀ t i, (ρ t i i).re = ∑ j, w t j*normSq (V t i j))
    (hw : ∀ j, Tendsto (fun t => w t j) (𝓝[≠] 0) (𝓝 (p j)))
    (hv : ∀ i, Tendsto (fun t => V t i i) (𝓝[≠] 0) (𝓝 1))
    (hu : ∀ i j, i ≠ j → Tendsto (fun t => V t i j / (t:ℂ)) (𝓝[≠] 0) (𝓝 (U i j)))
    (hf : ∀ i, p i = 0 → ∀ᶠ t in 𝓝[≠] (0:ℝ), w t i = 0) :
    Tendsto (fun t => ((compressed p (ρ t)).trace.re-1)/t) (𝓝[≠] 0) (𝓝 0) ∧
    Tendsto (fun t => 2*(1-(compressed p (ρ t)).trace.re)/t^2) (𝓝[≠] 0)
      (𝓝 (metric p L L/4)) := by
  have he := spectral_loss (q:=fun _ => 0) h hp hr ht hc ha hh hdiag hw hv hu (by
    intro i hi
    apply tendsto_const_nhds.congr'
    filter_upwards [hf i hi] with t ht'
    simp [ht'])
  simp only [ite_self,Finset.sum_const_zero,add_zero,← trace_eq hl hl] at he
  refine ⟨?_,he⟩
  have ht' : Tendsto (fun t : ℝ => t) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hy := (he.mul ht').div_const (-2)
  rw [mul_zero,zero_div] at hy
  apply hy.congr'
  filter_upwards [self_mem_nhdsWithin] with t ht0
  have hne : t ≠ 0 := ht0
  field_simp
  ring

open QatlibQuantumMeasurement.Papers.BuresRank16.MainResults

/-- The unrestricted reading of (21) fails where a population
opens quadratically, even for commuting density matrices. -/
public theorem rank_change_exception :
    (∀ t, (purityDensity t).PosSemidef ∧ (purityDensity t).trace = 1) ∧
    spectralQFI 0 = 0 ∧
    Tendsto buresQuotient (𝓝[≠] (0:ℝ)) (𝓝 1) ∧
    ¬ Tendsto buresQuotient (𝓝[≠] (0:ℝ)) (𝓝 (spectralQFI 0/4)) := by
  refine ⟨purity_density_isDensity,spectral_qfi_zero,bures_quotient_tendsto,?_⟩
  intro h
  have he := tendsto_nhds_unique bures_quotient_tendsto h
  norm_num [spectral_qfi_zero] at he

end
end QatlibQuantumMeasurement.Papers.FidSuscQFI14.Spectral
