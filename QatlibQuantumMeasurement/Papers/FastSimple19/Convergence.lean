module

public import QatlibQuantumMeasurement.Papers.FastSimple19.Projections
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# The exact-data convergence theorem in arXiv:1912.05754v2

A sweep through informationally complete data strictly decreases the
error unless already at the solution. In finite dimension the bounded
orbit has a converging subsequence. Its limit must have unchanged error,
and so is the generator itself. The proof concerns Eq. (5) with exact
compatible data. No termination rule or finite-sample rate is used.
-/

open Matrix Filter Topology
open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.FastSimple19

private theorem picard {M : Type*} [MetricSpace M] [ProperSpace M]
    {F : M → M} (h : ∀ {x y : M}, x ≠ y → dist (F x) (F y) < dist x y)
    {y : M} (hy : F y = y) (x : M) :
    Tendsto (fun n : ℕ => F^[n] x) atTop (𝓝 y) := by
  have hle (u v : M) : dist (F u) (F v) ≤ dist u v := by
    by_cases e : u = v
    · simp [e]
    · exact (h e).le
  have hc : LipschitzWith 1 F :=
    LipschitzWith.of_dist_le_mul (fun u v => by simpa using hle u v)
  let u := fun n : ℕ => F^[n] x
  let d := fun n => dist (u n) y
  have hd : Antitone d := by
    apply antitone_nat_of_succ_le
    intro n
    have e := hle (u n) y
    rw [hy] at e
    simpa only [d,u,Function.iterate_succ_apply'] using e
  have hlim := tendsto_atTop_ciInf hd (show BddBelow (Set.range d) from
    ⟨0,by rintro _ ⟨n,rfl⟩; exact dist_nonneg⟩)
  have hmem (n) : u n ∈ Metric.closedBall y (d 0) :=
    Metric.mem_closedBall.mpr (hd (Nat.zero_le n))
  obtain ⟨a,_,φ,hφ,hsub⟩ := (isCompact_closedBall y (d 0)).tendsto_subseq hmem
  have e₁ : dist a y = ⨅ n, d n :=
    tendsto_nhds_unique (hsub.dist tendsto_const_nhds) (hlim.comp hφ.tendsto_atTop)
  have e₂ : dist (F a) y = ⨅ n, d n := by
    have e := hlim.comp ((tendsto_add_atTop_nat 1).comp hφ.tendsto_atTop)
    have ht := (hc.continuous.continuousAt.tendsto.comp hsub).dist
      (tendsto_const_nhds (x := y))
    apply tendsto_nhds_unique ht
    simpa only [Function.comp_def,d,u,Function.iterate_succ_apply'] using e
  have ha : a = y := by
    by_contra hne
    have hlt := h hne
    rw [hy,e₁,e₂] at hlt
    exact lt_irrefl _ hlt
  rw [ha,dist_self] at e₁
  rw [tendsto_iff_dist_tendsto_zero, e₁]
  exact hlim

/-- Theorem III.1. Informational completeness is expressed as injectivity
of the list of expectation functionals. The seed may be arbitrary. -/
public theorem exact_convergence {d : ℕ} {ι : Type*}
    {E : ι → Matrix (Fin d) (Fin d) ℂ} {p : ι → ℂ}
    (he : ∀ i, (E i).IsHermitian) (hn : ∀ i, (E i*E i).trace ≠ 0)
    (hic : Function.Injective (fun X => fun i => (X * E i).trace))
    {l : List ι} (hl : ∀ i, i ∈ l)
    {T : Matrix (Fin d) (Fin d) ℂ} (hT : IsGeneratorState E p T) :
    (∀ X, pioSeq E p l X = X ↔ X = T) ∧
    ∀ X, Tendsto (fun n : ℕ => (pioSeq E p l)^[n] X) atTop (𝓝 T) := by
  have ht := pioSeq_fixed E p T hT l
  have hs := @sweep_strict d ι E he hn hic p l hl
  refine ⟨fun X => ⟨fun hx => ?_,fun e => e.symm ▸ ht⟩, fun X => picard hs ht X⟩
  by_contra hne
  have h := hs (X := X) (Y := T) hne
  rw [hx,ht] at h
  exact lt_irrefl _ h

end QatlibQuantumMeasurement.Papers.FastSimple19
