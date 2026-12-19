module

public import QatlibQuantumMeasurement.Papers.EquidistQST09.FourierBlock
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Positivity

/-!
# The multimode phase grid and the orientation of the Fourier transform

Equations (5)–(7) and (16)–(21) of arXiv:2205.11444v1. The phase labels
−N to N−1 form a full residue system modulo 2N. Here n is the largest
allowed occupation, so N=n+1. The column of D acting on |k⟩ has phases
m−k. Taking its bra on the left in (16) reverses the sign. We keep both
Fourier conventions explicit.
-/

open Finset QatlibQuantumMeasurement.Papers.EquidistQST09

namespace QatlibQuantumMeasurement.Papers.IonSideband22

variable {d n : ℕ}

/-- Fock indices in the rectangular cutoff including zero. -/
public abbrev Occupation (d n : ℕ) := Fin d → Fin (n+1)

/-- Phase labels for (5), with an independent angle in each mode. -/
public abbrev PhaseGrid (d n : ℕ) := Fin d → ZMod (2*(n+1))

/-- Multi-index m−n embedded in the doubled phase grid. -/
@[expose] public def offset (a b : Occupation d n) : PhaseGrid d n :=
  fun i => ((a i).val : ZMod (2*(n+1))) - (b i).val

/-- The doubled period prevents aliasing between any two differences
of allowed occupation indices, including differences of mixed sign. -/
public theorem offset_eq_iff (a b x y : Occupation d n) :
    offset a b = offset x y ↔ ∀ i, (a i).val + (y i).val = (x i).val + (b i).val := by
  rw [funext_iff]
  refine forall_congr' fun i => ?_
  dsimp only [offset]
  rw [sub_eq_sub_iff_add_eq_add, ← Nat.cast_add, ← Nat.cast_add]
  constructor
  · intro he
    have h := congrArg ZMod.val he
    rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h
  exact fun h => congrArg Nat.cast h

/-- Product of the characters of the individual displacement angles. -/
@[expose] public noncomputable def phase (l p : PhaseGrid d n) : ℂ :=
  ∏ i, charVal (2*(n+1)) (l i) (p i)

private lemma phase_add (l r p : PhaseGrid d n) :
    phase (l+r) p = phase l p * phase r p := by
  simp only [phase, Pi.add_apply, charVal_add_left, prod_mul_distrib]

private lemma phase_star (l p : PhaseGrid d n) : star (phase l p) = phase (-l) p := by
  have hnorm : ‖phase l p‖ = 1 := by
    simp only [phase, charVal, omega, norm_prod, norm_pow, Complex.norm_exp_ofReal_mul_I,
      one_pow, Finset.prod_const_one]
  have hn : phase l p ≠ 0 := norm_ne_zero_iff.mp (hnorm ▸ one_ne_zero)
  apply mul_right_cancel₀ hn
  rw [← phase_add, neg_add_cancel, Complex.star_def, Complex.conj_mul', hnorm]
  simp [phase, charVal]

/-- Character sum in (19), with normalization (2N)⁻ᵈ. It is the
character sum, not the entire weighted Fourier coefficient, that is
nonzero exactly on the matched frequency. -/
public theorem phase_sum_eq19 (l : PhaseGrid d n) :
    (∑ p : PhaseGrid d n, phase l p) = if l = 0 then (↑(2*(n+1) : ℕ) : ℂ)^d else 0 := by
  unfold phase
  rw [← Fintype.prod_sum (fun i p => charVal (2*(n+1)) (l i) p)]
  simp_rw [sum_charVal]
  split
  · next he => simp [he]
  · next he =>
      obtain ⟨i,hi⟩ := Function.ne_iff.mp he
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

private lemma normalized (l p : PhaseGrid d n) :
    ((↑(2*(n+1) : ℕ) : ℂ)^d)⁻¹ * ∑ t, phase l t * phase (-p) t =
      if l = p then 1 else 0 := by
  simp_rw [← phase_add, phase_sum_eq19, ← sub_eq_add_neg, sub_eq_zero]
  split
  · apply inv_mul_cancel₀
    exact pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
  · exact mul_zero _

/-- Negative-exponent transform as displayed on the left of (6). -/
@[expose] public noncomputable def dft (q : PhaseGrid d n → ℂ) (l : PhaseGrid d n) : ℂ :=
  ((↑(2*(n+1) : ℕ) : ℂ)^d)⁻¹ * ∑ p, q p * phase (-l) p

/-- A phase-expanded population with coefficient K for row a, column b.
The product of the d real radial factors in (7) is one choice of K. -/
@[expose] public noncomputable def harmonicSignal
    (K ρ : Occupation d n → Occupation d n → ℂ) (p : PhaseGrid d n) : ℂ :=
  ∑ a, ∑ b, K a b * ρ a b * phase (offset a b) p

/-- Under the phase expansion used in (19) the DFT isolates the indicated
diagonal, including all boundary indices in the finite support. -/
public theorem select_diagonal_eq19 (K ρ : Occupation d n → Occupation d n → ℂ)
    (l : PhaseGrid d n) :
    dft (harmonicSignal K ρ) l =
      ∑ a, ∑ b, if offset a b = l then K a b * ρ a b else 0 := by
  unfold dft harmonicSignal
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine sum_congr rfl fun b _ => ?_
  simp_rw [mul_assoc (K a b * ρ a b), ← Finset.mul_sum]
  rw [mul_left_comm, normalized]
  split <;> simp

/-- The k-th displacement column, with its known radial entries v and
the m−k phase in each mode. The occupation k can exceed the input cutoff. -/
@[expose] public noncomputable def displacementColumn (v : Occupation d n → ℂ)
    (k : Fin d → ℕ) (p : PhaseGrid d n) (a : Occupation d n) : ℂ :=
  v a * phase (fun j => (↑(a j).val - k j)) p

/-- The measured population in (16) with D† on the left. -/
@[expose] public noncomputable def displaced (v : Occupation d n → ℂ) (k : Fin d → ℕ)
    (ρ : Occupation d n → Occupation d n → ℂ) (p : PhaseGrid d n) : ℂ :=
  ∑ a, ∑ b, star (displacementColumn v k p a) * ρ a b * displacementColumn v k p b

/-- For the order D†ρD of (16), negative-exponent DFT at l selects
column minus row equal to l. This is the sign correction to (6), (20). -/
public theorem corrected_dft_eq6 (v : Occupation d n → ℂ) (k : Fin d → ℕ)
    (ρ : Occupation d n → Occupation d n → ℂ) (l : PhaseGrid d n) :
    dft (displaced v k ρ) l =
      ∑ a, ∑ b, if offset b a = l then star (v a) * v b * ρ a b else 0 := by
  let K := fun b a => star (v a) * v b
  have he : displaced v k ρ = harmonicSignal K (fun b a => ρ a b) := by
    funext p
    unfold displaced harmonicSignal
    rw [Finset.sum_comm]
    refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
    let f := fun x : Occupation d n => (fun j => (↑(x j).val - k j) : PhaseGrid d n)
    have h : -f a + f b = offset b a := by
      ext i
      simp only [f, offset, Pi.add_apply, Pi.neg_apply]
      abel
    change star (v a * phase (f a) p) * ρ a b * (v b * phase (f b) p) =
      star (v a) * v b * ρ a b * phase (offset b a) p
    rw [star_mul, phase_star, ← h, phase_add]
    ring
  rw [he, select_diagonal_eq19, Finset.sum_comm]

end QatlibQuantumMeasurement.Papers.IonSideband22
