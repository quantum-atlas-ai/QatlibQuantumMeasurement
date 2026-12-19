module

public import QatlibQuantumMeasurement.Papers.WangScholz19.FiniteTail
public import QatlibQuantumMeasurement.Concepts.FiniteEvent
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Simultaneous confidence and the Bloch half-spaces

This includes individual effects and any finite family of grouped
effects on the very same sample. Only the n trials are independent.
-/

namespace QatlibQuantumMeasurement.Papers.WangScholz19

variable {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] {n : ℕ}

/-- Theorem 1 and Appendix B, with upper endpoint 1 at full count.
Use singleton sets for the original POVM. -/
public theorem confidence (p : I → ℝ) (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (S : J → Finset I) (ε : J → ℝ) (he : ∀ j, 0 < ε j) (q : J → ℕ → ℝ)
    (hq : ∀ j, Upper n (ε j) (q j)) :
    1 - ∑ j, ε j ≤ ∑ w : Fin n → I,
      if ∀ j, (∑ i ∈ S j, p i) ≤ q j (hits (S j) w) then mass p w else 0 := by
  let bad := fun (w : Fin n → I) j =>
    if q j (hits (S j) w) < ∑ i ∈ S j, p i then mass p w else 0
  have ht : ∑ w : Fin n → I, mass p w = 1 := by
    unfold mass
    rw [← Fintype.prod_sum (κ:=fun _ : Fin n => I) (fun _ i => p i)]
    simp [hs]
  have hbad : (∑ w : Fin n → I, ∑ j, bad w j) ≤ ∑ j, ε j := by
    rw [Finset.sum_comm]
    exact Finset.sum_le_sum fun j _ => one_sided p hp hs (S j) (he j) (hq j)
  refine (sub_le_sub_left hbad _).trans ?_
  rw [← ht,← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun w _ => ?_
  have hw : 0 ≤ mass p w := Finset.prod_nonneg fun _ _ => hp _
  have hb (j : J) (_ : j ∈ Finset.univ) : 0 ≤ bad w j := by
    unfold bad
    split <;> first | assumption | exact le_rfl
  split
  · exact sub_le_self _ (Finset.sum_nonneg hb)
  · rename_i h
    push Not at h
    obtain ⟨j,hj⟩ := h
    apply sub_nonpos.mpr
    have hle := Finset.single_le_sum hb (Finset.mem_univ j)
    simpa [bad,hj] using hle

/-- Existence of a full cutoff function with the endpoint convention. -/
public theorem upper_exists (n : ℕ) {ε : ℝ} (he : 0 < ε) (hu : ε < 1) :
    ∃ q, Upper n ε q := by
  choose f hf using fun k (h : k < n) => exists_root h he hu
  exact ⟨fun k => if h : k < n then f k h else 1,by simp,fun k h => by simpa [h] using hf k h⟩

open Matrix Complex

variable {d : ℕ} {L : Type*} [Fintype L] [DecidableEq L]

/-- Coordinate representation on p. 2, with denominator m. -/
@[expose] public noncomputable def bloch (H : L → Matrix (Fin d) (Fin d) ℂ)
    (r : L → ℝ) (c m : ℝ) :=
  (m:ℂ)⁻¹ • (1 + ∑ j, ((c*r j:ℝ):ℂ) • H j)

/-- Corollary 1. Compute the Born trace using the normalization
tr(HᵢHⱼ)=2δᵢⱼ and c²=d(d−1)/2. -/
public theorem halfspace [NeZero d] (H : L → Matrix (Fin d) (Fin d) ℂ)
    (h0 : ∀ i, (H i).trace = 0)
    (h2 : ∀ i j, (H i*H j).trace = if i=j then 2 else 0)
    (r η : L → ℝ) {c m : ℝ} (hc : 2*c^2 = d*(d-1:ℝ)) (hm : 0 < m) (q : ℝ) :
    (bloch H η c m * bloch H r c d).trace.re ≤ q ↔
      1 + (d-1:ℝ)*(∑ j, r j*η j) ≤ m*q := by
  let D := fun x : L → ℝ => ∑ j, ((c*x j:ℝ):ℂ) • H j
  have htr (x : L → ℝ) : (D x).trace = 0 := by
    simp [D,trace_sum,trace_smul,h0]
  have hp : (D η * D r).trace = ((2*c^2*(∑ j, r j*η j):ℝ):ℂ) := by
    unfold D
    rw [Finset.sum_mul,trace_sum,ofReal_mul,ofReal_sum,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum,trace_sum]
    simp [trace_smul,h2]
    ring
  have he : ((1+D η)*(1+D r)).trace =
      ((d*(1+(d-1:ℝ)*(∑ j, r j*η j)):ℝ):ℂ) := by
    rw [add_mul,one_mul,mul_add,mul_one,trace_add,trace_add,trace_add,htr,htr,hp,hc]
    simp [trace_one]
    ring
  have hd : (d:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne d
  change (((m:ℂ)⁻¹ • (1+D η)) * (((d:ℝ):ℂ)⁻¹ • (1+D r))).trace.re ≤ q ↔ _
  rw [smul_mul_assoc,mul_smul_comm,trace_smul,trace_smul,he]
  simp only [smul_eq_mul,← ofReal_inv,← ofReal_mul,ofReal_re]
  rw [inv_mul_cancel_left₀ hd,inv_mul_le_iff₀ hm]


open MeasureTheory

/-- Appendix A, Lemma 1. Different experiments may have dependent
confidence events on a common probability space. -/
public theorem combine {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (G : J → Set Ω) (hg : ∀ j, MeasurableSet (G j))
    (ε : J → ℝ) (h : ∀ j, 1 - ε j ≤ μ.real (G j)) :
    1 - ∑ j, ε j ≤ μ.real (⋂ j, G j) := by
  have he : ∀ j, μ.real (G j)ᶜ ≤ ε j := by
    intro j
    rw [probReal_compl_eq_one_sub (hg j)]
    linarith [h j]
  have hb := Concepts.FiniteEvent.measureReal_le_sum_of_cover μ (⋂ j, G j)ᶜ
    (fun j => (G j)ᶜ) (by simp [Set.compl_iInter]) ε he
  rw [probReal_compl_eq_one_sub (MeasurableSet.iInter hg)] at hb
  linarith

end QatlibQuantumMeasurement.Papers.WangScholz19
