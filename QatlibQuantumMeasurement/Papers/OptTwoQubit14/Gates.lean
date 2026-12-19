module

public import QatlibQuantumMeasurement.Papers.OptTwoQubit14.Readout
import Mathlib.Tactic.FinCases

/-!
# Local gates and the controlled-NOT reduction in Section IV

Rows and columns use computational order 00, 01, 10, 11.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.OptTwoQubit14
noncomputable section
local notation "T" => Matrix (Fin 4) (Fin 4) ℂ

/-- The gate maps |j⟩ to c(j) |p(j)⟩. -/
@[expose] public def gate (p : Fin 4 → Fin 4) (c : Fin 4 → ℂ) : T :=
  Matrix.of fun i j => if p j = i then c j else 0

/-- Controlled NOT with first qubit as control. -/
@[expose] public def controlled : T := gate ![0,1,3,2] (fun _ => 1)

/-- Optional phase S on the first qubit and optional X on the second. -/
@[expose] public def localGate (s x : Bool) : T :=
  gate (if x then ![1,0,3,2] else id) (if s then ![1,1,I,I] else fun _ => 1)

private lemma effect (p : Fin 4 → Fin 4) (c : Fin 4 → ℂ) (i j : Fin 4) (z : ℂ) :
    gate p c * single i j z * (gate p c)ᴴ =
    single (p i) (p j) (c i*z*star (c j)) := by
  ext k l
  rw [Matrix.mul_apply]
  simp [Matrix.mul_apply,Matrix.single_apply,gate,ite_and]
  split_ifs <;> simp_all

private lemma conjugate (p : Fin 4 → Fin 4) (c : Fin 4 → ℂ) (i j : Fin 4) (z : ℂ) :
    gate p c * transition i j z * (gate p c)ᴴ =
    transition (p i) (p j) (c j*z*star (c i)) := by
  rw [transition,mul_add,add_mul,effect,effect,transition]
  simp only [star_mul,star_star]
  congr 2 <;> ring

/-- Equation (24), including the joint product of the two gates. -/
public theorem local_conversion :
    localGate true false * gpo 12 * (localGate true false)ᴴ = gpo 13 ∧
    localGate false true * gpo 12 * (localGate false true)ᴴ = gpo 14 ∧
    localGate true true * gpo 12 * (localGate true true)ᴴ = gpo 15 := by
  change _ * transition 1 2 1 * _ = transition 1 2 I ∧
    _ * transition 1 2 1 * _ = transition 0 3 1 ∧
    _ * transition 1 2 1 * _ = transition 0 3 I
  simp [localGate,conjugate]

/-- Equation (25) as actual conjugation by the controlled gate. -/
public theorem controlled_conversion :
    controlledᴴ = controlled ∧ controlled * controlled = 1 ∧
    controlled * gpo 12 * controlled = gpo 10 ∧
    controlled * gpo 13 * controlled = gpo 11 ∧
    controlled * gpo 14 * controlled = gpo 6 ∧
    controlled * gpo 15 * controlled = gpo 7 := by
  have ha : controlledᴴ = controlled := by
    ext i j;fin_cases i <;> fin_cases j <;> simp [controlled,gate]
  have hm : controlled * controlled = 1 := by
    ext i j;fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.mul_apply,Fin.sum_univ_four,controlled,gate,Matrix.one_apply]
  have h (i j : Fin 4) (z : ℂ) :
      controlled * transition i j z * controlled =
      transition (![0,1,3,2] i) (![0,1,3,2] j) z := by
    nth_rw 2 [← ha]
    simp [controlled,conjugate]
  exact ⟨ha,hm,h 1 2 1,h 1 2 I,h 0 3 1,h 0 3 I⟩

end
end QatlibQuantumMeasurement.Papers.OptTwoQubit14
