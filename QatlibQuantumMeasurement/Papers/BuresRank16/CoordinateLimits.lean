module

public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Coordinate limits in Appendix C

Along coordinate i, the contribution of a vanishing eigenvalue is
controlled by p(t)/t², ∂ᵢp(t)/t, and ∂ⱼp(t)/t. The quotient below is
the ordinary Fisher term, zero at zero population. We separate the
quadratic opening from branches that stay zero on the line.
-/

open Filter Topology

namespace QatlibQuantumMeasurement.Papers.BuresRank16

variable {ι : Type*} [Fintype ι]

/-- The spectral diagonal contribution. The argument f includes all
other terms already continuous on the line. -/
@[expose] public noncomputable def lineInfo (f : ℝ → ℝ)
    (p a b : ι → ℝ → ℝ) (x : ℝ) :=
  f x + ∑ k, a k x * b k x / p k x

@[expose] public noncomputable def lineCorrected (f : ℝ → ℝ)
    (p a b H : ι → ℝ → ℝ) (x : ℝ) :=
  lineInfo f p a b x + 2 * ∑ k, if p k x = 0 then H k x else 0

/-- The two branch cases used in the expansions of Appendix C.
For a quadratic opening, d is the positive coordinate Hessian. -/
@[expose] public def Along (p a b H : ℝ → ℝ) : Prop :=
  (H 0 = 0 ∧ ∀ᶠ x in 𝓝[≠] 0, p x = 0) ∨
    ∃ d : ℝ, 0 < d ∧
      Tendsto (fun x => p x/x^2) (𝓝[≠] 0) (𝓝 (d/2)) ∧
      Tendsto (fun x => a x/x) (𝓝[≠] 0) (𝓝 d) ∧
      Tendsto (fun x => b x/x) (𝓝[≠] 0) (𝓝 (H 0))

private lemma term (p a b H : ℝ → ℝ)
    (hp : ContinuousAt p 0) (ha : ContinuousAt a 0) (hb : ContinuousAt b 0)
    (hh : ContinuousAt H 0) (h : p 0=0 → Along p a b H) :
    Tendsto (fun x => a x * b x / p x) (𝓝[≠] 0)
      (𝓝 (a 0*b 0/p 0 + 2*(if p 0=0 then H 0 else 0))) ∧
    Tendsto (fun x => if p x=0 then H x else 0) (𝓝[≠] 0) (𝓝 0) := by
  by_cases hz : p 0 = 0
  · simp only [hz,div_zero,ite_true,zero_add]
    rcases h hz with ⟨h0,hp⟩ | ⟨d,hd,hdp,hda,hdb⟩
    · constructor
      · rw [h0,mul_zero]
        apply tendsto_const_nhds.congr'
        filter_upwards [hp] with x hx
        simp [hx]
      · have hh' := hh.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))
        rw [h0] at hh'
        exact hh'.congr' (hp.mono (fun _ hx => (ite_eq_left hx).symm))
    · constructor
      · have he := (hda.mul hdb).div hdp (by positivity)
        rw [show d*H 0/(d/2) = 2*H 0 by field_simp] at he
        apply he.congr'
        filter_upwards [self_mem_nhdsWithin] with x hx
        have hn : x ≠ 0 := hx
        change a x/x * (b x/x) / (p x/x^2) = _
        rw [div_mul_div_comm,← sq,div_div_div_cancel_right₀ (by positivity)]
      · have he := hdp.eventually_ne (show d/2 ≠ 0 by positivity)
        apply tendsto_const_nhds.congr'
        filter_upwards [he] with x hx
        exact (ite_eq_right (show p x ≠ 0 by intro hp';exact hx (by simp [hp']))).symm
  · simp only [hz,ite_false,mul_zero,add_zero]
    refine ⟨((ha.mul hb).div hp hz).tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    apply tendsto_const_nhds.congr'
    filter_upwards [(hp.tendsto.eventually_ne hz).filter_mono nhdsWithin_le_nhds] with x hx
    exact (ite_eq_right hx).symm

/-- Theorem 2 along either of the two named coordinates, for a finite
spectral splitting with the given branch behavior. -/
public theorem coordinate_limit (f : ℝ → ℝ) (p a b H : ι → ℝ → ℝ)
    (hf : ContinuousAt f 0) (hp : ∀ k, ContinuousAt (p k) 0)
    (ha : ∀ k, ContinuousAt (a k) 0) (hb : ∀ k, ContinuousAt (b k) 0)
    (hh : ∀ k, ContinuousAt (H k) 0) (h : ∀ k, p k 0=0 → Along (p k) (a k) (b k) (H k)) :
    Tendsto (lineInfo f p a b) (𝓝[≠] 0) (𝓝 (lineCorrected f p a b H 0)) ∧
      ContinuousAt (lineCorrected f p a b H) 0 := by
  have he (k : ι) := term _ _ _ _ (hp k) (ha k) (hb k) (hh k) (h k)
  have ht := (hf.tendsto.mono_left (nhdsWithin_le_nhds (s:={0}ᶜ))).add
    (tendsto_finsetSum Finset.univ fun k _ => (he k).1)
  have h1 : Tendsto (lineInfo f p a b) (𝓝[≠] 0) (𝓝 (lineCorrected f p a b H 0)) := by
    simp only [Finset.sum_add_distrib,← Finset.mul_sum,← add_assoc] at ht
    exact ht
  refine ⟨h1,continuousAt_iff_punctured_nhds.mpr ?_⟩
  have h2 := (tendsto_finsetSum Finset.univ fun k _ => (he k).2).const_mul 2
  simp only [Finset.sum_const_zero,mul_zero] at h2
  have ht' := h1.add h2
  rw [add_zero] at ht'
  exact ht'

end QatlibQuantumMeasurement.Papers.BuresRank16
