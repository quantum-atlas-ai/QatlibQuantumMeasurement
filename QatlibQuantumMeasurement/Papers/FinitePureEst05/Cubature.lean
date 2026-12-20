module
public import QatlibQuantumMeasurement.Papers.FinitePureEst05.FiniteQuadrature
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-! Finite simultaneous cubature of two adjacent pure-state moments.
The printed angular formula for the third-to-last angle is checked separately. -/

@[expose] public section
namespace QatlibQuantumMeasurement.Papers.FinitePureEst05
open MeasureTheory

private theorem compact_hull {X E : Type} [TopologicalSpace X] [CompactSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E} (hf : Continuous f) : IsCompact (convexHull ℝ (Set.range f)) := by
  classical
  let K := Fin (Module.finrank ℝ E + 2)
  let S (k : K) := {w : Fin k.val → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}
  have hS (k : K) : IsCompact (S k) := by
    refine (isCompact_Icc : IsCompact (Set.Icc (0 : Fin k.val → ℝ) 1)).of_isClosed_subset ?_ ?_
    · exact (isClosed_Ici (a := (0 : Fin k.val → ℝ))).inter
        (isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const)
    · intro w hw
      exact ⟨hw.1, fun i => (Finset.single_le_sum (fun j _ => hw.1 j) (Finset.mem_univ i)).trans
        (le_of_eq hw.2)⟩
  let pieces (k : K) (x : S k × (Fin k.val → X)) :=
    ∑ i, x.1.val i • f (x.2 i)
  have he : convexHull ℝ (Set.range f) = ⋃ k, Set.range (pieces k) := by
    ext v
    constructor
    · intro hv
      obtain ⟨I, _, z, w, h, hi, hp, hs, hz⟩ := eq_pos_convex_span_of_mem_convexHull hv
      have hcard := hi.card_le_finrank_succ
      have hb := (vectorSpan ℝ (Set.range z)).finrank_le
      let k : K := ⟨Fintype.card I, by omega⟩
      let e : Fin k.val ≃ I := (Fintype.equivFin I).symm
      choose u hu using fun i => h (Set.mem_range_self (f := z) i)
      refine Set.mem_iUnion.mpr ⟨k, (⟨w ∘ e, fun i => (hp _).le, (e.sum_comp w).trans hs⟩,
        u ∘ e), ?_⟩
      simp only [pieces, Function.comp_apply, hu]
      exact (e.sum_comp fun i => w i • z i).trans hz
    · intro hv
      obtain ⟨k, x, rfl⟩ := Set.mem_iUnion.mp hv
      exact mem_convexHull_of_exists_fintype x.1.val (f ∘ x.2) x.1.property.1
        x.1.property.2 (fun _ => Set.mem_range_self _) rfl
  rw [he]
  apply isCompact_iUnion
  intro k
  have : CompactSpace (S k) := isCompact_iff_compactSpace.mp (hS k)
  exact isCompact_range (show Continuous (pieces k) from
    continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)).smul
        (hf.comp ((continuous_apply i).comp continuous_snd)))

open scoped Matrix ComplexOrder

/-- Simultaneous positive quadrature on any compact representation of the
pure-state prior with moments (4) at N and N+1. The same finite family gives
a POVM on the symmetric support and the optimal fidelity at every input. -/
theorem finite_universal {X ι : Type} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] [Fintype ι] [DecidableEq ι] (N : ℕ)
    (μ : Measure X) [IsProbabilityMeasure μ] (ψ : X → ι → ℂ) (hc : Continuous ψ)
    (hu : ∀ x, (∑ i, Complex.normSq (ψ x i)) = 1) (hd : 0 < Fintype.card ι)
    (hm : ∀ n ∈ ({N,N+1} : Finset ℕ), ∀ i j : TensorBasis ι n,
      (∫ x, copyProjector n (ψ x) i j ∂μ) =
        (dimensionFactor (Fintype.card ι) n : ℂ)⁻¹ * symmetricProjector ι n i j) :
    ∃ (A : Type) (_ : Fintype A) (φ : A → ι → ℂ) (w : A → ℝ),
      (∀ a, ∑ i, Complex.normSq (φ a i) = 1) ∧ (∀ a, 0 < w a) ∧ ∑ a, w a = 1 ∧
      ExactMoment N φ w ∧ ExactMoment (N+1) φ w ∧
      (∀ a, (quadratureEffect N (φ a) (w a)).PosSemidef) ∧
      (∑ a, quadratureEffect N (φ a) (w a)) = symmetricProjector ι N ∧
      ∀ v : ι → ℂ, (∑ i, Complex.normSq (v i)) = 1 →
        estimateFidelity N φ w v = ((N : ℝ)+1)/(N+Fintype.card ι) := by
  classical
  let J := (n : ↥({N,N+1} : Finset ℕ)) × TensorBasis ι n.val × TensorBasis ι n.val
  let F (x : X) (j : J) := copyProjector j.1.val (ψ x) j.2.1 j.2.2
  have hF : Continuous F := by
    apply continuous_pi
    intro j
    simp only [F, copyProjector_entry]
    fun_prop
  have hI : Integrable F μ := hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hv := (convex_convexHull ℝ (Set.range F)).integral_mem (compact_hull hF).isClosed
    (Filter.Eventually.of_forall fun x => subset_convexHull ℝ _ (Set.mem_range_self (f := F) x)) hI
  obtain ⟨A, inst, z, w, hz, _, hp, hs, he⟩ := eq_pos_convex_span_of_mem_convexHull hv
  choose x hx using fun i => hz (Set.mem_range_self (f := z) i)
  have hmom (n : ℕ) (hn : n ∈ ({N,N+1} : Finset ℕ)) : ExactMoment n (ψ ∘ x) w := by
    ext i j
    let a : J := ⟨⟨n, hn⟩, i, j⟩
    have hh := congrFun he a
    have ht : (∫ x, F x ∂μ) a = ∫ x, F x a ∂μ :=
      ((ContinuousLinearMap.proj a : (J → ℂ) →L[ℝ] ℂ).integral_comp_comm hI).symm
    rw [Finset.sum_apply, ht] at hh
    simp only [Pi.smul_apply, ← hx, Complex.real_smul] at hh
    simp only [tensorMoment, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Function.comp_apply]
    exact hh.trans (hm n hn i j)
  have h₀ := hmom N (by simp)
  have h₁ := hmom (N+1) (by simp)
  have hM := exactMoment_povm N _ _ hd (fun i => (hp i).le) h₀
  exact ⟨A, inst, ψ ∘ x, w, fun i => hu _, hp, hs, h₀, h₁, hM.1, hM.2,
    fun v h => universal_fidelity N _ _ v hd h h₁⟩

open Real
/-- At d=2, N=1 and n=4 the shifted degree is four. For the monomial
χ₁² the stated I₁ rule uses four zero cosines. Its integral is π/8. -/
theorem printed_nodes :
    (∑ k : Fin 4, (π / 4) * (sin (2*π*(2*((k.val:ℝ)+1)-1)/4) ^ 2 *
      cos (2*π*(2*((k.val:ℝ)+1)-1)/4) ^ 2)) = 0 ∧
    (∫ x in (0:ℝ)..π, sin x ^ 2 * cos x ^ 2) = π/8 ∧ (0 : ℝ) < π/8 := by
  refine ⟨Finset.sum_eq_zero (fun k _ => ?_), ?_, by positivity⟩
  · rw [show 2*π*(2*((k.val:ℝ)+1)-1)/4 = π/2 + k.val*π by ring,
      Real.cos_add_nat_mul_pi, Real.cos_pi_div_two]
    simp
  · rw [integral_sin_sq_mul_cos_sq, show 4 * π = (4:ℕ) * π by norm_num, Real.sin_nat_mul_pi]
    simp
end QatlibQuantumMeasurement.Papers.FinitePureEst05
