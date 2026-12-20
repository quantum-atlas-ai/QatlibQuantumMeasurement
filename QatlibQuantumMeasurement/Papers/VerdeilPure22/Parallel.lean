module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.Regular
public import QatlibQuantumMeasurement.Papers.VerdeilPure22.OutcomeProb
public import Mathlib.Data.Fintype.Sum

/-! ## Parallel settings and selected rows of (9)–(17)

For every prefix, use the all-plus component of the X suffix. This fixes
the rows in advance. The resulting exceptional set can be larger than
that for a data-dependent choice of component in (17).
-/

@[expose] public section
open Complex MeasureTheory MeasureTheory.Measure
open QatlibQuantumMeasurement.Papers.MinimalONB23

namespace QatlibQuantumMeasurement.Papers.VerdeilPure22

noncomputable section

abbrev Bits (n : ℕ) := Fin n → Fin 2

variable {n : ℕ} {ι : Type}

def part (f : Bits (n+1) → ι) (a : Fin 2) (w : Bits n) : ι :=
  f (Fin.cons a w)

def branches : (n : ℕ) → (Bits n → ι) → QatlibQuantumMeasurement.Papers.MinimalONB23.Tree ι
  | 0, f => .tip (f ![])
  | n+1, f => .join (branches n (part f 0)) (branches n (part f 1))

private theorem occurs (f : Bits n → ι) (i : ι) :
    i ∈ (branches n f).leaves ↔ ∃ w, f w = i := by
  induction n with
  | zero =>
    simp only [branches, Tree.leaves, List.mem_singleton]
    exact ⟨fun h => ⟨![],h.symm⟩, fun ⟨w,h⟩ => h.symm.trans (congrArg f (Subsingleton.elim _ _))⟩
  | succ n ih =>
    rw [branches, Tree.leaves, List.mem_append, ih, ih]
    constructor
    · rintro (⟨w,rfl⟩|⟨w,rfl⟩)
      · exact ⟨Fin.cons 0 w,rfl⟩
      · exact ⟨Fin.cons 1 w,rfl⟩
    · rintro ⟨w,rfl⟩
      rcases (show w 0 = 0 ∨ w 0 = 1 by omega) with hw|hw
      · exact .inl ⟨Fin.tail w,by simp [part, ← hw]⟩
      · exact .inr ⟨Fin.tail w,by simp [part, ← hw]⟩

private theorem no_repeats (f : Bits n → ι) (hf : Function.Injective f) :
    (branches n f).leaves.Nodup := by
  induction n with
  | zero => simp [branches, Tree.leaves]
  | succ n ih =>
    have inj (a : Fin 2) : Function.Injective (part f a) := by
      intro v w he
      funext i
      simpa only [Fin.cons_succ] using congrFun (hf he) i.succ
    rw [branches, Tree.leaves, List.nodup_append]
    refine ⟨ih _ (inj 0), ih _ (inj 1), ?_⟩
    intro i hi j hj
    obtain ⟨v,rfl⟩ := (occurs _ _).mp hi
    obtain ⟨w,rfl⟩ := (occurs _ _).mp hj
    intro h
    have hh := congrFun (hf h) 0
    simp at hh

private theorem leaf_count (f : Bits n → ι) :
    (branches n f).leaves.length = 2^n := by
  induction n with
  | zero => simp [branches, Tree.leaves]
  | succ n ih => simp [branches, Tree.leaves, ih, pow_succ, mul_two]

/-- A tensor product of single-qubit bras on a computational subvector. -/
def row (v : Fin 2 → ℂ) (x : Bits n → ℂ) : ℂ :=
  ∑ w : Bits n, (∏ i, v (w i)) * x w

theorem row_split (v : Fin 2 → ℂ) (x : Bits (n+1) → ℂ) :
    row v x = v 0 * row v (part x 0) + v 1 * row v (part x 1) := by
  unfold row
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, part, mul_assoc, Finset.mul_sum]

def plusX : Fin 2 → ℂ := fun _ => 1 / (Real.sqrt 2 : ℂ)

private theorem x_tail (z : ℂ) (f : Bits n → ι) (x : ι → ℂ) :
    (branches n f).carry ⟨z,-1⟩ x = row plusX (x ∘ f) := by
  induction n with
  | zero =>
    simp [Tree.carry, branches, row]
    exact congrArg (x ∘ f) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [branches, Tree.carry, ih, ih, row_split]
    change (_ - (-1 : ℂ) * _) / _ = 1 / (Real.sqrt 2 : ℂ) * row plusX (x ∘ part f 0) +
      1 / (Real.sqrt 2 : ℂ) * row plusX (x ∘ part f 1)
    ring

/-- The first X or Y outcome on the next qubit with an all-plus X suffix. -/
def intensity (z : ℂ) (x : Bits (n+1) → ℂ) : ℝ :=
  normSq ((row plusX (part x 0) + z * row plusX (part x 1)) / (Real.sqrt 2 : ℂ))

/-- Every non-leaf uses two settings with the same Z prefix. -/
def reads : (n : ℕ) → (Bits n → ℂ) → (Bits n → ℂ) → Prop
  | 0, _, _ => True
  | n+1, x, y => reads n (part x 0) (part y 0) ∧ reads n (part x 1) (part y 1) ∧
    intensity 1 x = intensity 1 y ∧ intensity (-I) x = intensity (-I) y

private theorem seen (f : Bits n → ι) (x y : ι → ℂ)
    (hz : ∀ i, normSq (x i) = normSq (y i)) (h : reads n (x ∘ f) (y ∘ f)) :
    (branches n f).same ⟨1,-1⟩ ⟨-I,-1⟩ x y := by
  induction n with
  | zero => exact hz _
  | succ n ih =>
    rw [reads] at h
    rw [branches, Tree.same]
    refine ⟨ih _ h.1, ih _ h.2.1, ?_, ?_⟩
    · unfold Tree.signal
      rw [x_tail,x_tail,x_tail,x_tail]
      have he := h.2.2.1
      simp only [intensity, normSq_div, normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at he
      exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp he
    · unfold Tree.signal
      rw [x_tail,x_tail,x_tail,x_tail]
      have he := h.2.2.2
      simp only [intensity, normSq_div, normSq_ofReal, Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ 2)] at he
      exact (div_left_inj' (by norm_num : (2:ℝ) ≠ 0)).mp he

/-- In (17) any suffix component with a nonzero cross term suffices. -/
theorem component_phase {a b t u : ℂ} (ha : a ≠ 0) (hb : b ≠ 0)
    (ht : normSq t = 1) (hu : normSq u = 1)
    (hx : normSq (a + t*b) = normSq (a + u*b))
    (hy : normSq (a + t*(-I*b)) = normSq (a + u*(-I*b))) : t = u := by
  have aux (z : ℂ) (h : normSq (a + t*z) = normSq (a + u*z)) :
      (t * (star a*z)).re = (u * (star a*z)).re := by
    rw [normSq_add_phase_mul _ _ _ ht, normSq_add_phase_mul _ _ _ hu] at h
    linarith
  refine phase_unique_of_im_ne_zero ?_ (aux b hx) (aux (-I*b) hy)
  rw [show star a * (-I*b) = -I*(star a*b) by ring, star_mul, star_neg,
    show star I = -I by simp, neg_neg, ← mul_assoc, star_def, mul_conj]
  simpa using (normSq_pos.mpr (mul_ne_zero (star_ne_zero.mpr ha) hb)).ne'

/-- One computational setting, two per level, two signal rows per merge. -/
theorem settings_and_rows (n : ℕ) :
    Fintype.card (Unit ⊕ (Fin n × Fin 2)) = 2*n+1 ∧
    2^n + 2*(branches n id).merges = 3*2^n-2 ∧
    (2^n-1) + 2*(branches n id).merges = 3*(2^n-1) := by
  have h := (branches n (id : Bits n → Bits n)).solve_count
  rw [leaf_count] at h
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_unit, Fintype.card_fin]
  omega

/-- Recovery with the fixed selection of §IV C, omitting any one Z outcome.
Use an orthonormal coordinate map for the usual unit state sphere. -/
theorem parallel_recovery {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
    (μ : Measure E) [IsAddHaarMeasure μ] [SFinite μ] (e : E ≃L[ℝ] (Bits n → ℂ)) :
    ∀ᵐ (x : Metric.sphere (0 : E) 1) ∂μ.toSphere, ∀ (y : Bits n → ℂ) (k : Bits n),
      (∑ i, normSq (e x i)) = 1 → (∑ i, normSq (y i)) = 1 →
      (∀ i, i ≠ k → normSq (e x i) = normSq (y i)) → reads n (e x) y →
      ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a*e x i := by
  have H := Tree.sphere_reconstruction μ e (branches n id) ⟨1,-1⟩ ⟨-I,-1⟩
    (no_repeats id Function.injective_id) (fun i => (occurs _ _).mpr ⟨i,rfl⟩)
    (by simp)
  filter_upwards [H] with x hx
  intro y k h₁ h₂ hk hr
  apply hx y
  apply seen _ _ _ _ hr
  intro i
  by_cases hi : i = k
  · subst i
    exact eq_on_last_of_eq_on_all_but_one h₁ h₂ k hk
  exact hk i hi

end
end QatlibQuantumMeasurement.Papers.VerdeilPure22
