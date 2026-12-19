module

public import QatlibQuantumMeasurement.Papers.FourDMin3P19.BandedTomography
public import QatlibQuantumMeasurement.Concepts.CoherenceReadout

/-!
# Three shifted projectors, arXiv:1903.05709v1, page 2

The reference is the outcome of a choice *after* a population measurement.
The two counts in the paper refer to different protocols.
-/

namespace QatlibQuantumMeasurement.Papers.FourDMin3P19

open Matrix Complex QatlibQuantumMeasurement.Concepts.Coherence
open scoped ComplexOrder

private theorem unit_phases :
    star phaseOne * phaseOne = 1 ∧ star phaseTwo * phaseTwo = 1 ∧
    star phaseThree * phaseThree = 1 := by
  have hs := sqrtTwo_sq
  simp only [phaseOne, phaseTwo, phaseThree, star_def, map_div₀, map_add,
    map_mul, map_sub, map_neg, map_one, map_ofNat, conj_I, conj_ofReal]
  have hsq : (sqrtTwo : ℂ) ^ 2 = 2 := by rw [pow_two, ← ofReal_mul, hs]; norm_num
  constructor
  · linear_combination (1 / 2 : ℂ) * hsq - (sqrtTwo : ℂ) ^ 2 / 4 * I_sq
  constructor
  · linear_combination (1 / 2 : ℂ) * hsq - (sqrtTwo : ℂ) ^ 2 / 4 * I_sq
  · linear_combination (1 / 2 : ℂ) * hsq - (sqrtTwo : ℂ) ^ 2 / 4 * I_sq

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ}

/-- Eq. (3) directly from the normalized Born measurements of Eq. (2).
The matrix identity also applies to the mixed inputs of Eq. (5). -/
public theorem three_projectors (A : Matrix ι ι ℂ) (i j : ι) :
    (readout A i j phaseOne - readout A i j phaseTwo) +
      I * (readout A i j phaseThree - readout A i j phaseTwo) = sqrtTwo * A i j := by
  obtain ⟨h₁,h₂,h₃⟩ := unit_phases
  rw [readout_eq A i j h₁, readout_eq A i j h₂, readout_eq A i j h₃]
  simp only [phaseOne, phaseTwo, phaseThree, star_def, map_div₀, map_add,
    map_mul, map_sub, map_neg, map_one, map_ofNat, conj_I, conj_ofReal]
  linear_combination (sqrtTwo : ℂ) * (A j i - A i j) / 2 * I_sq

/-- The visibility from the same three settings, including the diagonal
population product on the right side of the test in Eq. (5). -/
public theorem purity_from_settings (ha : A.PosSemidef) {r : ι} (hr : A r r ≠ 0) :
    Pure A ↔ ∀ j, j ≠ r →
      let s := (readout A r j phaseOne - readout A r j phaseTwo) +
        I * (readout A r j phaseThree - readout A r j phaseTwo)
      star s * s = 2 * A r r * A j j := by
  rw [reference_iff ha hr]
  refine forall_congr' fun j => forall_congr' fun _ => ?_
  dsimp only
  rw [three_projectors, star_mul, ha.isHermitian.apply, star_def, conj_ofReal]
  have hs : (sqrtTwo : ℂ) * sqrtTwo = 2 := by rw [← ofReal_mul, sqrtTwo_sq]; simp
  rw [show A j r * sqrtTwo * (sqrtTwo * A r j) =
      (sqrtTwo : ℂ) * sqrtTwo * (A j r * A r j) by ring, hs, mul_assoc]
  simp

/-- A fixed nonzero reference, its population and the three outcomes at
each of the other coordinates uniquely determine the pure density. -/
public theorem fixed_reference (ha : A.PosSemidef) (hb : B.PosSemidef)
    (hpa : Pure A) (hpb : Pure B) {r : ι} (hr : A r r ≠ 0) (h0 : A r r = B r r)
    (h : ∀ j, j ≠ r → ∀ z ∈ ({phaseOne,phaseTwo,phaseThree} : Set ℂ),
      readout A r j z = readout B r j z) :
    A = B ∧ 1 + 3 * (Fintype.card ι - 1) = 3 * Fintype.card ι - 2 := by
  have he (j : ι) : A r j = B r j := by
    by_cases hj : j = r
    · subst j; exact h0
    apply mul_left_cancel₀ (show (sqrtTwo : ℂ) ≠ 0 by exact_mod_cast sqrtTwo_ne_zero)
    rw [← three_projectors, ← three_projectors, h j hj phaseOne (by simp),
      h j hj phaseTwo (by simp), h j hj phaseThree (by simp)]
  refine ⟨?_, psi_budget_with_reference _ (Fintype.card_pos_iff.mpr ⟨r⟩)⟩
  ext i j
  apply mul_right_cancel₀ hr
  rw [columns ha (hpa.saturates r j), ← ha.isHermitian.apply i r, he, he,
    hb.isHermitian.apply, h0, columns hb (hpb.saturates r j)]

omit [DecidableEq ι] in
/-- The canonical measurement has a strictly positive largest population
on every trace-one input, including ones with zero first coordinate. -/
public theorem choose_reference [Nonempty ι] (ht : A.trace = 1) :
    ∃ r, A r r ≠ 0 ∧ ∀ i, (A i i).re ≤ (A r r).re := by
  obtain ⟨r,_,hr⟩ := Finset.exists_max_image Finset.univ
    (fun i => (A i i).re) Finset.univ_nonempty
  refine ⟨r, ?_, fun i => hr i (Finset.mem_univ _)⟩
  intro he
  have hle := Finset.sum_le_card_nsmul _ _ _ hr
  have hs := congrArg Complex.re ht
  rw [trace, Complex.re_sum] at hs
  simp only [diag_apply, one_re] at hs
  norm_num [he, hs] at hle

/-- The universal adaptive protocol and its outcome count. For the selected
reference the data identify a pure target even among positive inputs.
Purity of the competing state follows from the measured equalities. -/
public theorem adaptive_reconstruction [Nonempty ι] (ha : A.PosSemidef)
    (ht : A.trace = 1) (hp : Pure A) :
    ∃ r, (∀ i, (A i i).re ≤ (A r r).re) ∧
      Fintype.card ι + 3 * (Fintype.card ι - 1) = 4 * Fintype.card ι - 3 ∧
      ∀ B : Matrix ι ι ℂ, B.PosSemidef → (∀ i, A i i = B i i) →
        (∀ j, j ≠ r → ∀ z ∈ ({phaseOne,phaseTwo,phaseThree} : Set ℂ),
          readout A r j z = readout B r j z) → A = B := by
  obtain ⟨r,hr,hm⟩ := choose_reference ht
  refine ⟨r,hm,measurement_budget _,fun B hb hd h => ?_⟩
  have hpb : Pure B := by
    apply (purity_from_settings hb (show B r r ≠ 0 by rw [← hd]; exact hr)).mpr
    intro j hj
    dsimp only
    rw [← h j hj phaseOne (by simp), ← h j hj phaseTwo (by simp),
      ← h j hj phaseThree (by simp), ← hd, ← hd]
    exact (purity_from_settings ha hr).mp hp j hj
  exact (fixed_reference ha hb hp hpb hr (hd r) h).1

end QatlibQuantumMeasurement.Papers.FourDMin3P19
