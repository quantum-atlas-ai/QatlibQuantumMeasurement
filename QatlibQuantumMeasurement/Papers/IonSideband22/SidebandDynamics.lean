module

public import QatlibQuantumMeasurement.Papers.IonSideband22.JointResponse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.Ring

/-!
# Simultaneous blue-sideband rotations

Equation (3) of arXiv:2205.11444v1 preserves, for each addressed ion, the
pair consisting of down at k and up at k+1. In this basis the generator
−iH has a raising entry g z and a lowering entry −g z̄, where g is the
Rabi frequency times √(k+1) and z is the laser phase. We check the full
system of amplitude equations for a common pulse duration.
-/

open Finset

namespace QatlibQuantumMeasurement.Papers.IonSideband22

variable {d : ℕ}

/-- One occupation block, initialized at down. -/
@[expose] public noncomputable def spinFactor (g : ℝ) (z : ℂ) (b : Bool) (t : ℝ) : ℂ :=
  if b then z * Real.sin (g*t) else Real.cos (g*t)

private noncomputable def step (g : ℝ) (z : ℂ) (b : Bool) : ℂ :=
  if b then g * z else -g * star z

private lemma dFactor (g : ℝ) (z : ℂ) (hz : ‖z‖ = 1) (b : Bool) (t : ℝ) :
    HasDerivAt (spinFactor g z b) (step g z b * spinFactor g z (!b) t) t := by
  have ht : HasDerivAt (fun s => g*s) g t := by
    simpa using (hasDerivAt_id' t).const_mul g
  have he : star z * z = 1 := by rw [Complex.star_def, Complex.conj_mul', hz]; norm_num
  cases b
  · change HasDerivAt (fun s => (Real.cos (g*s) : ℂ)) (-g * star z * (z * Real.sin (g*t))) t
    rw [mul_assoc, ← mul_assoc (star z), he, one_mul]
    convert ht.cos.ofReal_comp using 1
    push_cast
    ring
  · change HasDerivAt (fun s => z * (Real.sin (g*s) : ℂ)) (g * z * Real.cos (g*t)) t
    convert ht.sin.ofReal_comp.const_mul z using 1
    push_cast
    ring

/-- The amplitude of b in the block starting in occupations k. -/
@[expose] public noncomputable def spinWave (Ω : Fin d → ℝ) (z : Fin d → ℂ)
    (k : Fin d → ℕ) (b : Fin d → Bool) (t : ℝ) : ℂ :=
  ∏ j, spinFactor (Real.sqrt ((k j : ℝ)+1) * Ω j) (z j) (b j) t

/-- Entrywise action of −i times (3). For component b the input of the
j-th summand is the component with precisely bit j flipped. -/
@[expose] public noncomputable def generator (Ω : Fin d → ℝ) (z : Fin d → ℂ)
    (k : Fin d → ℕ) (ψ : (Fin d → Bool) → ℂ) (b : Fin d → Bool) : ℂ :=
  ∑ j, (if b j then (Real.sqrt ((k j : ℝ)+1) * Ω j : ℝ) * z j
        else -(Real.sqrt ((k j : ℝ)+1) * Ω j : ℝ) * star (z j)) *
    ψ (Function.update b j (!(b j)))

/-- Initial data and Schrödinger equation for every spin configuration
and every occupation block in the model of (3). -/
public theorem simultaneous_rotation_eq3 (Ω : Fin d → ℝ) (z : Fin d → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) (k : Fin d → ℕ) (b : Fin d → Bool) (t : ℝ) :
    spinWave Ω z k b 0 = (if b = (fun _ => false) then 1 else 0) ∧
    HasDerivAt (spinWave Ω z k b) (generator Ω z k (fun c => spinWave Ω z k c t) b) t := by
  classical
  constructor
  · split
    · next he => simp [he, spinWave, spinFactor]
    · next he =>
        obtain ⟨i,hi⟩ := Function.ne_iff.mp he
        exact prod_eq_zero (mem_univ i) (by
          have h : b i = true := Bool.eq_true_of_not_eq_false hi
          simp [spinFactor, h])
  let g (i : Fin d) := Real.sqrt ((k i : ℝ)+1) * Ω i
  have hh := HasDerivAt.fun_finsetProd (u := univ) (fun i _ => dFactor (g i) (z i) (hz i) (b i) t)
  convert hh using 1
  · rfl
  unfold generator
  refine Finset.sum_congr rfl fun i _ => ?_
  let c := Function.update b i (!(b i))
  have he : spinWave Ω z k c t = spinFactor (g i) (z i) (!(b i)) t *
      ∏ j ∈ univ.erase i, spinFactor (g j) (z j) (b j) t := by
    unfold spinWave
    rw [← mul_prod_erase _ _ (mem_univ i)]
    congr 1
    · simp [c, g]
    exact prod_congr rfl fun j hj => by rw [show c j = b j from
      Function.update_of_ne (mem_erase.mp hj).1 _ _]
  change step (g i) (z i) (b i) * spinWave Ω z k c t = _
  rw [he, smul_eq_mul]
  ring

/-- Taking Born probabilities removes the pulse phases and gives the
joint all-down kernel in Eq. (4), for arbitrary d and k. -/
public theorem simultaneous_readout_eq4 (Ω : Fin d → ℝ) (z : Fin d → ℂ)
    (hz : ∀ j, ‖z j‖ = 1) (k : Fin d → ℕ) (t : ℝ) :
    (∑ b, ‖spinWave Ω z k b t‖^2) = 1 ∧
    ‖spinWave Ω z k (fun _ => false) t‖^2 = response Ω t k := by
  have he (b : Fin d → Bool) : ‖spinWave Ω z k b t‖^2 = amplitude Ω t k b ^ 2 := by
    rw [spinWave, amplitude, norm_prod, ← prod_pow, ← prod_pow]
    refine prod_congr rfl fun j _ => ?_
    cases b j <;> simp only [spinFactor, branch, angle, Bool.false_eq_true, ↓reduceIte,
      norm_mul, hz, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  simp only [he, spin_normalized, down_weight, and_self]

end QatlibQuantumMeasurement.Papers.IonSideband22
