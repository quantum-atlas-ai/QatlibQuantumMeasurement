module

public import QatlibQuantumMeasurement.Papers.EdgeBlock08.SpectralReconstruction
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Four edge preparations in Eqs. (5.1)–(5.9)

The measured vector depends on the first row of the initial rotation.
The two polar settings select the diagonal blocks. Two independent
relative phases of the equatorial rows then separate the cross blocks.
-/

open Matrix
open scoped ComplexConjugate

namespace QatlibQuantumMeasurement.Papers.EdgeBlock08

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Apply a single-qubit operator to the measured edge. -/
def edgeAction (R : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
  fun x y => if x.2 = y.2 then R x.1 y.1 else 0

/-- Formula (5.4b) in block coordinates. -/
theorem edge_block (R : Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) (i j : d) :
    initialBlock (edgeAction R) ρ i j =
      R 0 0 * ρ (0,i) (0,j) * conj (R 0 0) + R 0 1 * ρ (1,i) (0,j) * conj (R 0 0) +
      (R 0 0 * ρ (0,i) (1,j) * conj (R 0 1) + R 0 1 * ρ (1,i) (1,j) * conj (R 0 1)) := by
  have h : initialBlock (edgeAction R) ρ =
      transition (edgeAction R * ρ * (edgeAction R)ᴴ) := by
    simp only [initialBlock, transition, Matrix.mul_assoc]
  rw [h, transition_apply]
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, edgeAction, mul_ite,
    ite_mul, add_mul, apply_ite (starRingEnd ℂ), Finset.sum_add_distrib]
  ring

/-- Four initial settings and all the prescribed prefix lengths suffice when
(5.9) holds and the two equatorial measurement rows resolve both quadratures. -/
theorem four_settings_injective (W : Matrix (Fin 2 × d) (Fin 2 × d) ℂ)
    (S L : Matrix d d ℂ) (lam : d → ℂ)
    (hV : transition W * S = S * diagonal lam) (hSL : S * L = 1)
    (hdist : Function.Injective (spectralNode lam))
    (hnz : ∀ p : d × d, spectralNode lam p * (Sᴴ * S) p.2 p.1 ≠ 0)
    (R : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ) (a b : ℂ) (ha : a ≠ 0) (hb : b ≠ 0)
    (hu : R 0 0 = ![1,0]) (hd : R 1 0 = ![0,-1])
    (hx : R 2 0 = ![a,-a]) (hy : R 3 0 = ![b,-Complex.I*b])
    {ρ σ : Matrix (Fin 2 × d) (Fin 2 × d) ℂ}
    (h : ∀ r k, k < Fintype.card d ^ 2 →
      jointTrace W (edgeAction (R r)) ρ k = jointTrace W (edgeAction (R r)) σ k) :
    ρ = σ := by
  have hB (r : Fin 4) :
      initialBlock (edgeAction (R r)) ρ = initialBlock (edgeAction (R r)) σ := by
    apply reducedTrace_injective (transition W) S L lam hV hSL hdist hnz
    intro k hk
    rw [← joint_eq_reduced, ← joint_eq_reduced]
    apply h
    simpa only [Fintype.card_prod, sq] using hk
  ext ⟨s,i⟩ ⟨t,j⟩
  have hval (r : Fin 4) := congrArg (fun M : Matrix d d ℂ => M i j) (hB r)
  have h0 : ρ (0,i) (0,j) = σ (0,i) (0,j) := by simpa [edge_block,hu] using hval 0
  have h1 : ρ (1,i) (1,j) = σ (1,i) (1,j) := by simpa [edge_block,hd] using hval 1
  have h2 : ρ (0,i) (1,j) + ρ (1,i) (0,j) = σ (0,i) (1,j) + σ (1,i) (0,j) := by
    have hac : conj a ≠ 0 := by simpa using ha
    apply mul_left_cancel₀ (mul_ne_zero ha hac)
    have he := hval 2
    simp [edge_block,hx,h0,h1] at he
    linear_combination -he
  have h3 : ρ (0,i) (1,j) - ρ (1,i) (0,j) = σ (0,i) (1,j) - σ (1,i) (0,j) := by
    have hbc : conj b ≠ 0 := by simpa using hb
    apply mul_left_cancel₀ (mul_ne_zero Complex.I_ne_zero (mul_ne_zero hb hbc))
    have he := hval 3
    simp [edge_block,hy,h0,h1] at he
    linear_combination he
  fin_cases s <;> fin_cases t
  · exact h0
  · change ρ (0,i) (1,j) = σ (0,i) (1,j)
    linear_combination h2 / 2 + h3 / 2
  · change ρ (1,i) (0,j) = σ (1,i) (0,j)
    linear_combination h2 / 2 - h3 / 2
  · exact h1

/-- Four initial settings, each observed at all prefix lengths through
the square of the unmeasured dimension. Here m = M−1. -/
theorem edge_prefix_count (m : ℕ) :
    Fintype.card (Fin 4 × Fin (2^m) × Fin (2^m)) = 4 * 2^(2*m) := by
  simp [mul_comm 2 m, pow_mul, sq]

end QatlibQuantumMeasurement.Papers.EdgeBlock08
