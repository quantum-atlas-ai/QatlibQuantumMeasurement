module

public import QatlibQuantumMeasurement.Concepts.CoherenceReadout
public import QatlibQuantumMeasurement.Papers.FiveBasesPure14.PureStateBases

/-!
# Alternating readout in arXiv:1411.2789v1

The odd starting parity includes the closing pair in even dimension.
In odd dimension the unique uncovered coordinate of each matching is
used as its own canonical vector. The argument uses only consecutive
pairs, so relabeling the two outcomes of the closing pair is harmless.
-/

namespace QatlibQuantumMeasurement.Papers.FiveBasesPure14

open Matrix Complex QatlibQuantumMeasurement.Concepts.Coherence

variable {n : ℕ}

/-- Partners for the two matchings in Eq. (4), including the wrap for
even dimension. A fixed point denotes a one-element block. -/
@[expose] public def partner (s : Fin 2) (i : Fin n) : Fin n :=
  if i.val % 2 = s.val then
    if h : i.val + 1 < n then ⟨i.val + 1,h⟩
    else if n % 2 = 0 then ⟨0, by omega⟩ else i
  else if h : 0 < i.val then ⟨i.val - 1,by omega⟩
  else if n % 2 = 0 then ⟨n-1,by omega⟩ else i

private theorem invol (s : Fin 2) (i : Fin n) : partner s (partner s i) = i := by
  apply Fin.ext
  let f (k : ℕ) := if k % 2 = s.val then
    if k + 1 < n then k + 1 else if n % 2 = 0 then 0 else k
    else if 0 < k then k - 1 else if n % 2 = 0 then n - 1 else k
  have e (k : Fin n) : (partner s k).val = f k.val := by
    unfold partner f
    split_ifs <;> rfl
  rw [e,e]
  unfold f
  split_ifs <;> omega

/-- One vector per coordinate. The order inside each pair selects the
positive and negative outcomes, respectively. -/
@[expose] public noncomputable def basisVector (s : Fin 2) (z : ℂ) (i : Fin n) : Fin n → ℂ :=
  if partner s i = i then Pi.single i 1
  else if i < partner s i then pair i (partner s i) z
  else pair (partner s i) i (-z)

private theorem pair_dot {i j : Fin n} (h : i ≠ j) (z w : ℂ) :
    star (pair i j z) ⬝ᵥ pair i j w = (1 + star z * w) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by intro e; rw [e] at hs; norm_num at hs
  unfold pair
  rw [star_add, ← Pi.single_star, ← Pi.single_star, add_dotProduct,
    single_dotProduct, single_dotProduct]
  simp [h, Ne.symm h]
  field_simp
  rw [hs]
  ring

private theorem outside (s : Fin 2) (z : ℂ) {i k : Fin n}
    (hi : k ≠ i) (hj : k ≠ partner s i) : basisVector s z i k = 0 := by
  unfold basisVector
  split_ifs <;> simp [pair,hi,hj]

/-- Each setting is orthonormal. The list has exactly n members in
dimension n, equivalently the square change of coordinates is unitary. -/
public theorem setting_orthonormal (s : Fin 2) {z : ℂ} (hz : star z * z = 1)
    (i j : Fin n) :
    star (basisVector s z i) ⬝ᵥ basisVector s z j = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    unfold basisVector
    split
    · rw [← Pi.single_star, single_dotProduct]; simp
    · next h =>
        split
        · rw [pair_dot (Ne.symm h), hz]; norm_num
        · rw [pair_dot h, star_neg, neg_mul_neg, hz]; norm_num
  rw [ite_eq_right hij]
  by_cases hp : partner s i = j
  · subst j
    unfold basisVector
    rw [invol, ite_eq_right (Ne.symm hij), ite_eq_right hij]
    rcases lt_or_gt_of_ne hij with e|e
    · rw [ite_eq_left e, ite_eq_right (not_lt.mpr e.le), pair_dot hij, mul_neg, hz]; ring
    · rw [ite_eq_right (not_lt.mpr e.le), ite_eq_left e, pair_dot (Ne.symm hij), star_neg, neg_mul, hz]
      ring
  have hq : i ≠ partner s j := fun he => hp (by rw [he,invol])
  have ht : partner s i ≠ partner s j := fun he =>
    hij (by rw [← invol s i, he, invol])
  unfold dotProduct
  apply Finset.sum_eq_zero
  intro k _
  by_cases hk : k = i
  · subst k; rw [outside s z hij hq, mul_zero]
  by_cases hl : k = partner s i
  · subst k; rw [outside s z hp ht, mul_zero]
  rw [Pi.star_apply, outside s z hk hl, star_zero, zero_mul]

/-- The **two** probability differences directly expose the complex
coherence. The sign corresponds to the ordered matrix entry Aᵢⱼ. -/
public theorem quadratures (A : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    readout A i j 1 - readout A i j (-1) -
      I * (readout A i j I - readout A i j (-I)) = 2 * A i j := by
  have hi : star I * I = 1 := by simp
  rw [readout_eq A i j (z := 1) (by simp), readout_eq A i j (z := -1) (by simp),
    readout_eq A i j hi, readout_eq A i j (z := -I) (by simp)]
  simp only [star_neg,star_one,star_def,conj_I]
  linear_combination (A j i - A i j) * I_sq

/-- Joint data of the four settings from Table I. -/
@[expose] public def SameFour (A B : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ∀ (s : Fin 2) (z : ℂ), z ∈ ({1,I} : Set ℂ) → ∀ i,
    star (basisVector s z i) ⬝ᵥ (A *ᵥ basisVector s z i) =
    star (basisVector s z i) ⬝ᵥ (B *ᵥ basisVector s z i)

/-- Every consecutive pair is present in the four settings. No numerical
factor depending on the dimension occurs in this inversion. -/
public theorem four_readouts {A B : Matrix (Fin n) (Fin n) ℂ}
    (h : SameFour A B) {i j : Fin n} (hij : i.val + 1 = j.val) : A i j = B i j := by
  let s : Fin 2 := ⟨i.val % 2,by omega⟩
  have hp : partner s i = j := by
    simp [partner,s,hij]
  have hq : partner s j = i := by rw [← hp,invol]
  have hi : i < j := by omega
  have ep (z : ℂ) (hz : z ∈ ({1,I} : Set ℂ)) : readout A i j z = readout B i j z := by
    simpa [basisVector,hp,hi.ne',hi,readout] using h s z hz i
  have em (z : ℂ) (hz : z ∈ ({1,I} : Set ℂ)) : readout A i j (-z) = readout B i j (-z) := by
    simpa [basisVector,hq,hi.ne,not_lt.mpr hi.le,readout] using h s z hz j
  apply mul_left_cancel₀ (two_ne_zero (α := ℂ))
  rw [← quadratures, ← quadratures, ep 1 (by simp), em 1 (by simp),
    ep I (by simp), em I (by simp)]

end QatlibQuantumMeasurement.Papers.FiveBasesPure14
