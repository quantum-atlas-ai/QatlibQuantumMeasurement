module

public import QatlibQuantumMeasurement.Papers.IonSideband22.PhaseGrid
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# The two-level phase test of (6) and (20)

At unit radius and k=0 the vacuum and first excited entries of the
coherent column are e^(−1/2) and e^(−1/2) exp(iθ). A real input would
mask the sign error. The normalized pure input (1,i)/√2 distinguishes it.
-/

open Complex

namespace QatlibQuantumMeasurement.Papers.IonSideband22

local notation "D" => Occupation 1 1

private lemma two (f : D → ℂ) :
    (∑ a : D, f a) = f (fun _ => 0) + f (fun _ => 1) := by
  let e : (Fin 2) ≃ D :=
    ⟨fun a _ => a, fun v => v 0, fun _ => rfl, fun v => funext fun i => by
      rw [Subsingleton.elim i 0]⟩
  rw [← Equiv.sum_comp e, Fin.sum_univ_two]
  rfl

private noncomputable def probeVector (a : D) : ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) * (if a 0 = 0 then 1 else I)

/-- For a legitimate pure input the printed negative-frequency transform
selects −i/(2e), while the right side of (6) gives +i/(2e). -/
public theorem erratum_e001_fourier :
    ∃ ψ : D → ℂ, (∑ a, star (ψ a) * ψ a) = 1 ∧
      let ρ := fun a b => ψ a * star (ψ b)
      let r := (Real.exp (-(1/2)) : ℂ)
      let q := displaced (fun _ => r) (fun _ => 0) ρ
      let c := (Real.exp (-1) : ℂ)
      let l := offset (fun _ => (1 : Fin 2)) (fun _ : Fin 1 => (0 : Fin 2))
      dft q l = -I*c/2 ∧ c * ρ (fun _ => 1) (fun _ => 0) = I*c/2 ∧
        dft q l ≠ c * ρ (fun _ => 1) (fun _ => 0) := by
  let x : D := fun _ => 0
  let y : D := fun _ => 1
  let s := (Real.sqrt 2 : ℂ) / 2
  have hs : star s = s := by simp [s]
  have hs2 : s^2 = 1/2 := by
    have ht : (Real.sqrt 2 : ℂ)^2 = 2 := by
      exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    unfold s
    linear_combination ht/4
  have hx : probeVector x = s := by simp [probeVector,x,s]
  have hy : probeVector y = s*I := by simp [probeVector,y,s]
  have hj : star I = -I := Complex.conj_I
  refine ⟨probeVector,?_,?_⟩
  · rw [two]
    change star (probeVector x) * probeVector x + star (probeVector y) * probeVector y = _
    rw [hx, hy, star_mul, hs, hj]
    linear_combination 2 * hs2 - s^2 * I_sq
  intro ρ r q c l
  have hr : star r = r := Complex.conj_ofReal _
  have hr2 : r*r = c := by
    rw [show r = _ from rfl, ← Complex.ofReal_mul, ← Real.exp_add]
    norm_num [c]
  have hxy : ρ x y = -I/2 := by
    unfold ρ
    rw [hx,hy,star_mul,hs,hj]
    linear_combination -I*hs2
  have hyx : ρ y x = I/2 := by
    unfold ρ
    rw [hx,hy,hs]
    linear_combination I*hs2
  have hlo : l = offset y x := rfl
  have h0 : offset x x ≠ l := by
    rw [hlo, Ne, offset_eq_iff]
    exact fun h => by simpa [x,y] using h 0
  have h1 : offset y y ≠ l := by
    rw [hlo, Ne, offset_eq_iff]
    exact fun h => by simpa [x,y] using h 0
  have h2 : offset x y ≠ l := by
    rw [hlo, Ne, offset_eq_iff]
    exact fun h => by simpa [x,y] using h 0
  have hd : dft q l = -I*c/2 := by
    unfold q
    rw [corrected_dft_eq6, two, two, two]
    change (if offset x x = l then star r * r * ρ x x else 0) +
        (if offset y x = l then star r * r * ρ x y else 0) +
        ((if offset x y = l then star r * r * ρ y x else 0) +
        (if offset y y = l then star r * r * ρ y y else 0)) = _
    rw [ite_eq_right h0, ite_eq_left hlo.symm, ite_eq_right h2, ite_eq_right h1, hr, hr2, hxy]
    ring
  change _ ∧ c * ρ y x = _ ∧ _ ≠ c * ρ y x
  rw [hd, hyx]
  refine ⟨rfl,by ring,?_⟩
  have hc : c ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  intro he
  apply mul_ne_zero I_ne_zero hc
  linear_combination -he

end QatlibQuantumMeasurement.Papers.IonSideband22
