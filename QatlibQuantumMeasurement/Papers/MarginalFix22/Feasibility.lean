module

public import QatlibQuantumMeasurement.Papers.MarginalFix22.Imposition
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Propositions 8–10, feasibility of the affine sweep

We work with extended marginals. For Proposition 10 a Hilbert–Schmidt
estimate of each successive orthogonal replacement avoids assigning a
single parity to intersections that occur with different multiplicities.
-/

open Matrix Complex MeasureTheory Qatlib.Foundations.PureStateMath
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.MarginalFix22

variable {d : ℕ} {ι : Type*}
local notation "M" => Operator d

private noncomputable def energy (X : M) : ℝ := (X*X).trace.re

private lemma sum_sq {X : M} (h : X.IsHermitian) :
    energy X = ∑ i, (h.eigenvalues i)^2 := by
  let U := h.eigenvectorUnitary
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have he : X*X = (U : M) * (D*D) * (star U : M) := by
    conv_lhs => rw [h.spectral_theorem]
    rw [← map_mul,Unitary.conjStarAlgAut_apply]
    rfl
  unfold energy
  rw [he,trace_mul_cycle,Unitary.coe_star_mul_self,one_mul,diagonal_mul_diagonal,
    trace_diagonal, re_sum]
  simp [sq]

private lemma energy_nn {X : M} (h : X.IsHermitian) : 0 ≤ energy X := by
  rw [sum_sq h]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

private lemma energy_le {X : M} (h : IsDensityOperator X) : energy X ≤ 1 := by
  have hs : ∑ i, h.1.isHermitian.eigenvalues i = 1 := by
    have ht := congrArg Complex.re (h.1.isHermitian.trace_eq_sum_eigenvalues.symm.trans h.2)
    simpa [re_sum] using ht
  rw [sum_sq h.1.isHermitian,← hs]
  refine Finset.sum_le_sum fun i hi => ?_
  have hl := h.1.eigenvalues_nonneg i
  have hu := (Finset.single_le_sum (f:=h.1.isHermitian.eigenvalues)
    (fun j _ => h.1.eigenvalues_nonneg j) hi).trans hs.le
  nlinarith

private lemma shift_positive {X : M} (h : X.IsHermitian) (r : ℝ)
    (hr : ∀ i, 0 ≤ h.eigenvalues i + r) : (X + (r:ℂ) • (1 : M)).PosSemidef := by
  let U := h.eigenvectorUnitary
  let D := diagonal (fun i => (h.eigenvalues i : ℂ))
  have hd : (D + (r:ℂ) • (1:M)).PosSemidef := by
    rw [← diagonal_one,← diagonal_smul,diagonal_add]
    exact posSemidef_diagonal_iff.mpr fun i => by
      simpa [D,Complex.nonneg_iff] using hr i
  have eh : X + (r:ℂ) • (1:M) = Unitary.conjStarAlgAut ℂ _ U (D + (r:ℂ) • (1:M)) := by
    rw [map_add,map_smul,map_one]
    exact congrArg (· + (r:ℂ) • (1:M)) h.spectral_theorem
  rw [eh,Unitary.conjStarAlgAut_apply]
  exact hd.mul_mul_conjTranspose_same _

private lemma ball_positive {X : M} (h : X.IsHermitian) {r : ℝ} (hr : 0 < r)
    (he : energy X ≤ r^2) : (X + (r:ℂ) • (1 : M)).PosSemidef := by
  apply shift_positive h
  intro i
  rw [sum_sq h] at he
  have hi := (Finset.single_le_sum (f := fun j => (h.eigenvalues j)^2)
    (fun j _ => sq_nonneg _) (Finset.mem_univ i)).trans he
  nlinarith

variable (R : ι → Operator d →ₗ[ℂ] Operator d) (σ : ι → Operator d)

/-- The algebraic hypotheses of the extended partial traces. -/
@[expose] public def Consistent : Prop :=
  (∀ i X, R i (R i X) = R i X) ∧ (∀ i, R i (σ i) = σ i) ∧
  (∀ i j X, R j (R i X) = R i (R j X)) ∧ (∀ i j, R j (σ i) = R i (σ j)) ∧
  (∀ i, IsDensityOperator (σ i)) ∧ (∀ i X, (R i X).trace = X.trace) ∧
  (∀ i (X : M), X.IsHermitian → (R i X).IsHermitian)

private lemma sweep_properties (h : Consistent R σ) (is : List ι) (X : M)
    (hx : X.IsHermitian) (htr : X.trace = 1) : (sweep R σ is X).IsHermitian ∧ (sweep R σ is X).trace = X.trace := by
  obtain ⟨_,_,_,_,hs,ht,hh⟩ := h
  induction is with
  | nil => exact ⟨hx,rfl⟩
  | cons i is ih =>
    rw [sweep,impose]
    refine ⟨(ih.1.sub (hh i _ ih.1)).add (hs i).1.isHermitian,?_⟩
    rw [trace_add,trace_sub,ht,sub_self,zero_add,(hs i).2]
    exact htr.symm


/-- Proposition 8. Only the final operator has to be positive. -/
public theorem sweep_positive (h : Consistent R σ) (is : List ι) {X : M}
    (hx : IsDensityOperator X) (hp : (sweep R σ is X).PosSemidef) :
    IsDensityOperator (sweep R σ is X) ∧ ∀ i ∈ is, R i (sweep R σ is X) = σ i :=
  ⟨⟨hp, (sweep_properties R σ h is X hx.1.isHermitian hx.2).2.trans hx.2⟩,
    sweep_exact R σ h.1 h.2.1 h.2.2.1 h.2.2.2.1 is X⟩

private lemma cont_sweep (is : List ι) : Continuous (sweep R σ is) := by
  induction is with
  | nil => exact continuous_id
  | cons i is ih =>
    exact (ih.sub ((R i).continuous_of_finiteDimensional.comp ih)).add continuous_const

/-- Proposition 9. The successful set contains an open neighborhood
of the full-rank generator, for any full-support measure on states. -/
public theorem positive_volume [NeZero d] (h : Consistent R σ) (is : List ι) {X : M}
    (hx : X.PosDef) (ht : X.trace = 1) (he : ∀ i ∈ is, R i X = σ i)
    [MeasurableSpace {Y : M // IsDensityOperator Y}]
    (μ : Measure {Y : M // IsDensityOperator Y}) [μ.IsOpenPosMeasure] :
    ∃ U : Set {Y : M // IsDensityOperator Y}, IsOpen U ∧ 0 < μ U ∧
      ∀ Y ∈ U, IsDensityOperator (sweep R σ is Y.val) ∧
        ∀ i ∈ is, R i (sweep R σ is Y.val) = σ i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ hx.isHermitian.eigenvalues
    Finset.univ_nonempty
  let r := hx.isHermitian.eigenvalues i
  have hr : 0 < r := hx.eigenvalues_pos i
  have hshift := shift_positive hx.isHermitian (-r) (fun j =>
    by simpa [sub_eq_add_neg,r] using sub_nonneg.mpr (hi j (Finset.mem_univ j)))
  let T := fun Y : {Y : M // IsDensityOperator Y} => sweep R σ is Y.val - X
  let U := {Y | energy (T Y) < r^2}
  have hc : Continuous T := ((cont_sweep R σ is).comp continuous_subtype_val).sub continuous_const
  have hec : Continuous (fun Y => energy (T Y)) := by
    unfold energy Matrix.trace Matrix.diag
    fun_prop
  have hu : IsOpen U := isOpen_lt hec continuous_const
  have hn : U.Nonempty := by
    refine ⟨⟨X,hx.posSemidef,ht⟩,?_⟩
    have hfix := (fixed_iff R σ h.1 h.2.1 h.2.2.1 h.2.2.2.1 is X).mpr he
    simpa [U,T,energy,hfix] using sq_pos_of_pos hr
  refine ⟨U,hu, (hu.measure_ne_zero μ hn).bot_lt,?_⟩
  intro Y hY
  apply sweep_positive R σ h is Y.property
  have hh := (sweep_properties R σ h is Y.val Y.property.1.isHermitian Y.property.2).1
  have hp := (ball_positive (hh.sub hx.isHermitian) hr (le_of_lt hY)).add hshift
  rw [ofReal_neg,neg_smul] at hp
  convert hp using 1
  abel


/-- The maximally mixed density matrix and white-noise targets,
parameterized by the retained fraction t = 1−ε. -/
@[expose] public noncomputable def centre (d : ℕ) : Operator d := ((d:ℂ)⁻¹) • 1

@[expose] public noncomputable def noisy (t : ℝ) (i : ι) : M :=
  (t:ℂ) • σ i + ((1-t:ℝ):ℂ) • centre d

private lemma centre_density [NeZero d] : IsDensityOperator (centre d) := by
  have hd : (d:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  refine ⟨PosSemidef.one.smul (by positivity : 0 ≤ (d:ℂ)⁻¹),?_⟩
  simp [centre,trace_smul,hd]

private lemma noisy_consistent [NeZero d] (h : Consistent R σ) (h1 : ∀ i, R i 1 = 1)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) : Consistent R (noisy σ t) := by
  obtain ⟨hi,hf,hc,hs,hd,htr,hh⟩ := h
  have hm : ∀ i, R i (centre d) = centre d := fun i => by simp [centre,h1]
  refine ⟨hi,?_,hc,?_,?_,htr,hh⟩
  · intro i
    simp only [noisy,map_add,map_smul,hf,hm]
  · intro i j
    simp only [noisy,map_add,map_smul,hm,hs i j]
  · intro i
    have hc' : IsDensityOperator (centre d) := centre_density
    refine ⟨((hd i).1.smul (by simpa [Complex.nonneg_iff] using ht : 0 ≤ (t:ℂ))).add
      (hc'.1.smul (by simpa only [Complex.nonneg_iff,ofReal_re,ofReal_im,and_true] using sub_nonneg.mpr hu : 0 ≤ ((1-t:ℝ):ℂ))),?_⟩
    simp [noisy,trace_smul,(hd i).2,hc'.2]

private lemma centre_energy [NeZero d] (X : M) (ht : X.trace = 1) :
    energy (X - centre d) = energy X - 1/d := by
  have ht' := (centre_density (d:=d)).2
  have hq (Y : M) (hy : Y.trace = 1) : (Y * centre d).trace = (d:ℂ)⁻¹ := by
    simp [centre,trace_smul,hy]
  unfold energy
  rw [sub_mul,mul_sub,mul_sub,trace_sub,trace_sub,trace_sub,trace_mul_comm (centre d) X,
    hq X ht,hq (centre d) ht',sub_self,sub_zero]
  simp [← ofReal_natCast]

private lemma noisy_energy [NeZero d] (h : ∀ i, IsDensityOperator (σ i))
    (t : ℝ) (i : ι) : energy (noisy σ t i - centre d) ≤ t^2*(1-1/d) := by
  have he : noisy σ t i - centre d = (t:ℂ) • (σ i - centre d) := by
    rw [noisy,ofReal_sub,ofReal_one,sub_smul,one_smul,smul_sub]
    abel
  have hs (X : M) : energy ((t:ℂ) • X) = t^2 * energy X := by
    simp [energy,trace_smul,mul_re,sq,mul_assoc]
  rw [he,hs,centre_energy _ (h i).2]
  exact mul_le_mul_of_nonneg_left (sub_le_sub_right (energy_le (h i)) _) (sq_nonneg _)

private lemma pythagoras (X Y : M) (h : (X*Y).trace = 0) :
    energy (X+Y) = energy X + energy Y := by
  unfold energy
  rw [add_mul,mul_add,mul_add,trace_add,trace_add,trace_add,trace_mul_comm Y X,h]
  simp

private lemma replaced (P : M →ₗ[ℂ] M) (X T : M)
    (hi : ∀ Z, P (P Z) = P Z) (hf : P T = T) (hh : (P X).IsHermitian)
    (hs : ∀ Y Z, (P Y*Z).trace = (Y*P Z).trace) :
    energy (X - P X + T) ≤ energy X + energy T := by
  have he (Y : M) (hy : P Y = Y) : ((X-P X)*Y).trace = 0 := by
    rw [sub_mul,trace_sub,hs,hy,sub_self]
  have h := pythagoras _ _ (he (P X) (hi X))
  rw [sub_add_cancel] at h
  rw [pythagoras _ _ (he T hf)]
  linarith [energy_nn hh]

private lemma sweep_energy [NeZero d] (h : Consistent R σ) (h1 : ∀ i, R i 1 = 1)
    (hs : ∀ i X Y, (R i X*Y).trace = (X*R i Y).trace)
    (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1) (is : List ι) :
    energy (sweep R (noisy σ t) is (centre d) - centre d) ≤ is.length*(t^2*(1-1/d)) := by
  have hc := noisy_consistent R σ h h1 t ht hu
  have hd : IsDensityOperator (centre d) := centre_density
  induction is with
  | nil => simp [sweep,energy]
  | cons i is ih =>
    let X := sweep R (noisy σ t) is (centre d)
    let T := noisy σ t i
    have hh : X.IsHermitian := (sweep_properties R _ hc is _ hd.1.isHermitian hd.2).1
    have hm : R i (centre d) = centre d := by simp [centre,h1]
    have hf : R i (T-centre d) = T-centre d := by rw [map_sub,hm,hc.2.1]
    have hbound := replaced (R i) (X-centre d) (T-centre d) (hc.1 i) hf
      (hc.2.2.2.2.2.2 i _ (hh.sub hd.1.isHermitian)) (hs i)
    rw [map_sub,hm] at hbound
    have he : sweep R (noisy σ t) (i::is) (centre d) - centre d =
        X-centre d - (R i X-centre d) + (T-centre d) := by
      rw [sweep,impose]
      unfold T X
      abel
    rw [he,List.length_cons,Nat.cast_add,Nat.cast_one,add_mul,one_mul]
    exact hbound.trans (add_le_add ih (noisy_energy σ h.2.2.2.2.1 t i))


private lemma small (m d : ℕ) (hd : 0 < d) (hm : 2 ≤ m)
    {t : ℝ} (ht : 0 ≤ t) (hb : m*t*(d-1:ℝ) ≤ 1) :
    (m:ℝ)*(t^2*(1-1/d)) ≤ (1/(d:ℝ))^2 := by
  by_cases h : d = 1
  · simp [h]
  have hd' : (2:ℝ) ≤ d := by exact_mod_cast (show 2 ≤ d by omega)
  have hm' : (2:ℝ) ≤ m := by exact_mod_cast hm
  have hd0 : 0 < (d:ℝ) := by linarith
  have h1 : (d:ℝ) ≤ m*(d-1:ℝ) := by nlinarith
  have h2 : t*d ≤ 1 := by nlinarith [mul_le_mul_of_nonneg_left h1 ht]
  have h3 := mul_le_mul hb h2 (by positivity) (by norm_num)
  rw [div_pow,one_pow,le_div_iff₀ (by positivity)]
  convert h3 using 1
  · field_simp
  · norm_num

/-- Proposition 10. Each distinct marginal is imposed once. Every
count bounding this list length, in particular the size of the
intersection family containing it, yields the stated guarantee. -/
public theorem depolarized_sweep [NeZero d] (h : Consistent R σ)
    (h1 : ∀ i, R i 1 = 1)
    (hs : ∀ i X Y, (R i X*Y).trace = (X*R i Y).trace)
    (is : List ι) (t : ℝ) (ht : 0 ≤ t) (hu : t ≤ 1)
    (hb : is.length*t*(d-1:ℝ) ≤ 1) :
    IsDensityOperator (sweep R (noisy σ t) is (centre d)) ∧
      ∀ i ∈ is, R i (sweep R (noisy σ t) is (centre d)) = noisy σ t i := by
  have hc := noisy_consistent R σ h h1 t ht hu
  have hd : IsDensityOperator (centre d) := centre_density
  apply sweep_positive R _ hc is hd
  by_cases hm : 2 ≤ is.length
  · have he := (sweep_energy R σ h h1 hs t ht hu is).trans
      (small is.length d (Nat.pos_of_ne_zero (NeZero.ne d)) hm ht hb)
    have hh := (sweep_properties R _ hc is _ hd.1.isHermitian hd.2).1
    have hd0 : 0 < d := NeZero.pos d
    have hp := ball_positive (hh.sub hd.1.isHermitian) (by positivity) he
    simpa [centre] using hp
  · match is with
    | [] => exact hd.1
    | [i] =>
      have hm' : R i (centre d) = centre d := by simp [centre,h1]
      simpa [sweep,impose,hm'] using (hc.2.2.2.2.1 i).1
    | _::_::_ => simp at hm

end QatlibQuantumMeasurement.Papers.MarginalFix22
