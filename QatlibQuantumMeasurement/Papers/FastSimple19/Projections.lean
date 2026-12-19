module

public import QatlibQuantumMeasurement.Papers.FastSimple19.FastSimpleProjection
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Hilbert–Schmidt nonexpansiveness and its equality case

The error after imposing a compatible datum is perpendicular to the
removed component. Equality throughout a complete sweep forces all
the original constraints to hold simultaneously.
-/

open Matrix
open scoped Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.FastSimple19

variable {d : ℕ} {ι : Type*}

private theorem hs (X : Matrix (Fin d) (Fin d) ℂ) :
    ‖X‖ ^ 2 = (X * Xᴴ).trace.re := by
  rw [frobenius_norm_def, ← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp [trace,mul_apply,Complex.re_sum,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]


private theorem pythagoras (X Y : Matrix (Fin d) (Fin d) ℂ)
    (h : (X * Yᴴ).trace = 0) :
    ‖X + Y‖ ^ 2 = ‖X‖^2 + ‖Y‖^2 := by
  have h' := congrArg star h
  rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_conjTranspose,star_zero] at h'
  simp only [hs,conjTranspose_add,Matrix.mul_add,Matrix.add_mul,
    trace_add,h,h',add_zero,zero_add,Complex.add_re]

/-- Proposition II.1(3), with the exact Pythagorean residual. -/
public theorem pio_residual {E : Matrix (Fin d) (Fin d) ℂ} (he : E.IsHermitian)
    (hn : (E*E).trace ≠ 0) (p : ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ‖X - Y‖^2 = ‖pio E p X - pio E p Y‖^2 +
      ‖(X - Y) - (pio E p X - pio E p Y)‖^2 := by
  let A := pio E p X - pio E p Y
  let B := (X - Y) - A
  have hb : B = ((p - (Y*E).trace) / (E*E).trace -
        (p - (X*E).trace) / (E*E).trace) • E := by
    unfold B A pio
    rw [sub_smul]
    abel
  have ha : (A * E).trace = 0 := by
    unfold A
    rw [Matrix.sub_mul,trace_sub,pio_imposes _ _ _ hn,pio_imposes _ _ _ hn,sub_self]
  have h : (A * Bᴴ).trace = 0 := by
    rw [hb,conjTranspose_smul,he.eq,Matrix.mul_smul,trace_smul,ha,smul_zero]
  have hpy := pythagoras A B h
  rw [show A + B = X - Y by unfold B; abel] at hpy
  exact hpy

/-- The update is nonexpansive and equality forces the difference
between the inputs to be unchanged. -/
public theorem pio_nonexpansive {E : Matrix (Fin d) (Fin d) ℂ} (he : E.IsHermitian)
    (hn : (E*E).trace ≠ 0) (p : ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) :
    dist (pio E p X) (pio E p Y) ≤ dist X Y ∧
    (dist (pio E p X) (pio E p Y) = dist X Y → pio E p X - pio E p Y = X - Y) := by
  have ht := pio_residual he hn p X Y
  rw [dist_eq_norm,dist_eq_norm]
  constructor
  · nlinarith [sq_nonneg ‖(X - Y) - (pio E p X - pio E p Y)‖,norm_nonneg (X - Y)]
  · intro eq
    rw [eq] at ht
    have hz := (sq_eq_zero_iff.mp (add_eq_left.mp ht.symm))
    exact (sub_eq_zero.mp (norm_eq_zero.mp hz)).symm

variable {E : ι → Matrix (Fin d) (Fin d) ℂ} {p : ι → ℂ}

private theorem sweep (he : ∀ i, (E i).IsHermitian) (hn : ∀ i, (E i*E i).trace ≠ 0)
    (p : ι → ℂ) (X Y : Matrix (Fin d) (Fin d) ℂ) (l : List ι) :
    dist (pioSeq E p l X) (pioSeq E p l Y) ≤ dist X Y ∧
    (dist (pioSeq E p l X) (pioSeq E p l Y) = dist X Y →
      pioSeq E p l X - pioSeq E p l Y = X - Y ∧
      ∀ i ∈ l, (X * E i).trace = (Y * E i).trace) := by
  induction l with
  | nil => simp [pioSeq]
  | cons i l ih =>
    let U := pioSeq E p l X
    let V := pioSeq E p l Y
    have h := pio_nonexpansive (he i) (hn i) (p i) U V
    refine ⟨h.1.trans ih.1,fun eq => ?_⟩
    have hd : dist U V = dist X Y := le_antisymm ih.1 (eq ▸ h.1)
    have hsub := (h.2 (eq.trans hd.symm)).trans (ih.2 hd).1
    refine ⟨hsub,fun j hj => ?_⟩
    rcases List.mem_cons.mp hj with rfl | hm
    · apply sub_eq_zero.mp
      rw [← trace_sub,← Matrix.sub_mul,← hsub,Matrix.sub_mul,trace_sub,
        pio_imposes _ _ _ (hn _),pio_imposes _ _ _ (hn _),sub_self]
    · exact (ih.2 hd).2 j hm

/-- No nontrivial error direction survives a sweep of an informationally
complete family. The order may be arbitrary and repetitions are allowed. -/
public theorem sweep_strict (he : ∀ i, (E i).IsHermitian)
    (hn : ∀ i, (E i*E i).trace ≠ 0)
    (hic : Function.Injective (fun X => fun i => (X * E i).trace))
    (p : ι → ℂ) {l : List ι} (hl : ∀ i, i ∈ l)
    {X Y : Matrix (Fin d) (Fin d) ℂ} (hne : X ≠ Y) :
    dist (pioSeq E p l X) (pioSeq E p l Y) < dist X Y := by
  obtain ⟨h,e⟩ := sweep he hn p X Y l
  exact lt_of_le_of_ne h fun eq => hne (hic (funext fun i => (e eq).2 i (hl i)))

end QatlibQuantumMeasurement.Papers.FastSimple19
