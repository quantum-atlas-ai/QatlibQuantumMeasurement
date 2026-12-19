module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Suppressed Fisher blocks, (B27)–(B30)

In the state eigenbasis a rank-one effect of trace τ has coordinates
τ ψₖ ψᵢ*. We allow different completions at each sample, including
settings chosen on previous outcomes. All the estimates are uniform
in the setting and use only the aggregate trace budget. The entry
below is divided by the number of copies.
-/

open Filter Topology Complex

namespace QatlibQuantumMeasurement.Papers.DetectorNoise26

variable {Γ : Type*} {d : ℕ}

public structure Design (Γ : Type*) (d : ℕ) where
  τ : Γ → ℝ
  ψ : Γ → Fin d → ℂ
  ideal : Γ → ℝ

@[expose] public def Design.valid [Fintype Γ] (D : Design Γ d) : Prop :=
  (∀ g, 0 ≤ D.τ g) ∧ (∀ g i, ‖D.ψ g i‖ ≤ 1) ∧
    (∀ g, 0 ≤ D.ideal g) ∧ ∑ g, D.τ g = d

/-- Noisy outcome probability per normalized history weight. -/
@[expose] public noncomputable def Design.prob (D : Design Γ d) (p : ℝ) (g : Γ) :=
  D.τ g * (p / d + (1-p)*D.ideal g)

/-- The vector factor in (B27) with τ and √λᵢ taken outside. -/
@[expose] public noncomputable def Design.entry (D : Design Γ d) (p : ℝ) (g : Γ)
    (i k : Fin d) : ℂ :=
  (if i=k then ((p/d:ℝ):ℂ) else 0) + ((1-p:ℝ):ℂ) * D.ψ g k * star (D.ψ g i)

/-- The matrix element of the normalized block in (B28). -/
@[expose] public noncomputable def Design.block [Fintype Γ] (D : Design Γ d) (p a b : ℝ)
    (i j k l : Fin d) :=
  ∑ g, ((4 * Real.sqrt a * Real.sqrt b * (D.τ g ^ 2 / D.prob p g) : ℝ):ℂ) *
    D.entry p g i k * star (D.entry p g j l)

variable {p : ℝ}

private theorem factor {D : Design Γ d} {g : Γ} (ht : 0 ≤ D.τ g) (hi : 0 ≤ D.ideal g)
    (hd : 0 < d) (hp : 0 < p) (hu : p ≤ 1) :
    0 ≤ D.τ g ^ 2 / D.prob p g ∧ D.τ g ^ 2 / D.prob p g ≤ D.τ g * (d/p) := by
  by_cases hz : D.τ g = 0
  · simp [hz]
  have h : 0 < D.τ g := ht.lt_of_ne (Ne.symm hz)
  have hh : D.τ g * (p / d) ≤ D.prob p g := by
    unfold Design.prob
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right
      (mul_nonneg (sub_nonneg.mpr hu) hi)) ht
  have hw : 0 < D.τ g * (p / d) := by positivity
  refine ⟨div_nonneg (sq_nonneg _) (hw.le.trans hh),?_⟩
  calc
    _ ≤ D.τ g ^ 2 / (D.τ g * (p / d)) := div_le_div_of_nonneg_left (sq_nonneg _) hw hh
    _ = _ := by field_simp

private theorem amp_bound {D : Design Γ d} {g : Γ} (hv : ∀ i, ‖D.ψ g i‖ ≤ 1)
    (hd : 0 < d) (hp : 0 < p) (hu : p ≤ 1) (i k : Fin d) :
    ‖D.entry p g i k‖ ≤ 1 := by
  have hn : (1:ℝ) ≤ d := by exact_mod_cast hd
  have hm : ‖if i=k then ((p/d:ℝ):ℂ) else 0‖ ≤ p/d := by
    split
    · rw [norm_real,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    · rw [norm_zero];positivity
  unfold Design.entry
  apply (norm_add_le _ _).trans
  rw [norm_mul,norm_mul,norm_star,norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hu)]
  have h1 := mul_le_of_le_one_right (sub_nonneg.mpr hu) (hv k)
  have h2 := mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr hu) (norm_nonneg (D.ψ g k))) (hv i)
  linarith [div_le_self hp.le hn]

/-- Uniform in the number, weights and directions of the effects.
In particular τ→0 cannot offset a vanishing eigenvalue. -/
public theorem suppression [Fintype Γ] (D : Design Γ d) (h : D.valid)
    (hd : 0 < d) (hp : 0 < p) (hu : p ≤ 1) (a b : ℝ) (i j k l : Fin d) :
    ‖D.block p a b i j k l‖ ≤ (4 * Real.sqrt a * Real.sqrt b) * (d * (d/p)) := by
  obtain ⟨ht,hv,hi,hs⟩ := h
  let c := 4 * Real.sqrt a * Real.sqrt b
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ ∑ g, c * (D.τ g * (d/p)) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro g _
      obtain ⟨hf,hf'⟩ := factor (D:=D) (ht g) (hi g) hd hp hu
      rw [norm_mul,norm_mul,norm_star,norm_real,Real.norm_eq_abs]
      apply le_trans (mul_le_of_le_one_right (by positivity) (amp_bound (D:=D) (hv g) hd hp hu j l))
      apply le_trans (mul_le_of_le_one_right (by positivity) (amp_bound (D:=D) (hv g) hd hp hu i k))
      rw [abs_of_nonneg (mul_nonneg hc hf)]
      exact mul_le_mul_of_nonneg_left hf' hc
    _ = _ := by rw [← Finset.mul_sum,← Finset.sum_mul,hs]

/-- The relevant entries of (B28) tend to zero per copy even for
a different complete measurement design at every stage. -/
public theorem no_amplification {Ω : ℕ → Type*} [∀ n, Fintype (Ω n)]
    (D : ∀ n, Design (Ω n) d) (h : ∀ n, (D n).valid)
    (hd : 0 < d) (hp : 0 < p) (hu : p ≤ 1) {a b : ℕ → ℝ}
    (ha : Tendsto a atTop (𝓝 0)) (hb : ∀ n, b n ≤ 1) (i j k l : Fin d) :
    Tendsto (fun n => (D n).block p (a n) (b n) i j k l) atTop (𝓝 0) := by
  have he : Tendsto (fun n => 4 * Real.sqrt (a n) * (d * (d/p))) atTop (𝓝 0) := by
    simpa using ((ha.sqrt.const_mul 4).mul_const (d * (d/p)))
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine squeeze_zero (fun n => norm_nonneg _) (fun n => ?_) he
  have ht := suppression (D n) (h n) hd hp hu (a n) (b n) i j k l
  exact ht.trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (hb n))) (by positivity))

end QatlibQuantumMeasurement.Papers.DetectorNoise26
