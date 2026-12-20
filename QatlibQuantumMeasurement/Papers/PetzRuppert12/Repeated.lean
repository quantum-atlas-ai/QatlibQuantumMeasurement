module

public import QatlibQuantumMeasurement.Papers.Medlock20.Frequency
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! ## Repeated observations and the boundary of the Bloch ball -/

@[expose] public section
namespace QatlibQuantumMeasurement.Papers.PetzRuppert12
open Medlock20 Matrix

/-- The m-repeat estimate (7) with a known transverse contribution b.
Its variance in (8) decreases by the exact factor 1/m. -/
theorem repeated_variance {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∑ x, w x = 1)
    {m : ℕ} (hn : 0<m) (X : Fin m → Ω → Bool) (p : Bool → ℝ)
    (hm : ∀ i a, avg w (hit X i a) = p a)
    (hi : ∀ i j, i ≠ j → ∀ a b, avg w (fun x => hit X i a x * hit X j b x) = p a * p b)
    {z b l : ℝ} (hl : l ≠ 0) (he : 2*p true = 1 + b + z*l) :
    let estimate (x : Ω) := (2*(count X true x / m) - 1 - b)/l
    avg w (fun x => estimate x - z) = 0 ∧
    avg w (fun x => (estimate x - z)^2) = (4*p true*(1-p true)/l^2) / m := by
  intro estimate
  have eq (x : Ω) : estimate x - z = err X p (fun _ => l/2) true x := by
    unfold estimate err
    field_simp
    linear_combination (m:ℝ)*he
  simp_rw [eq]
  obtain ⟨h,g⟩ := diagonal_error hw hn hm hi (fun _ => l/2) true
  refine ⟨h,?_⟩
  rw [g]
  ring

/-- At the positive X eigenstate with x=1 and y=0 known, the Z
estimator makes the determinant strictly negative for every odd
sample size, for every possible number of positive readings. -/
theorem boundary_odd (n k : ℕ) :
    let z := 2*((k:ℝ)/(2*n+1))-1
    (!![(1+z)/2,1/2; 1/2,(1-z)/2] : Matrix (Fin 2) (Fin 2) ℝ).det < 0 := by
  intro z
  have hz : z ≠ 0 := by
    intro he
    have h : 2 * (k:ℝ) = 2*n+1 := by
      unfold z at he
      field_simp at he
      linarith
    have h' : 2*k = 2*n+1 := by exact_mod_cast h
    omega
  rw [det_fin_two]
  simp
  nlinarith [sq_pos_of_ne_zero hz]

end QatlibQuantumMeasurement.Papers.PetzRuppert12
