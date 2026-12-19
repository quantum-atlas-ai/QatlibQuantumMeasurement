module

public import Mathlib.Analysis.Fourier.AddCircle

/-!
# Angular integration of the displaced number distribution

The phase in a pair of matrix elements indexed by (n,m) is n−m.
The convention of the paper uses a positive multiplier exp(ilθ).
-/

open MeasureTheory AddCircle

namespace QatlibQuantumMeasurement.Papers.DispPhoton09

noncomputable section

/-- At fixed radius the weights are the matrix elements ρ(m,n)
times the radial displacement product of (3). -/
@[expose] public def angular {T : ℝ} (c : ℕ × ℕ → ℂ) (θ : AddCircle T) :=
  ∑' a : ℕ × ℕ, c a * fourier ((a.1:ℤ)-a.2) θ

/-- The actual Haar integral selects precisely the l-th diagonal.
The period can in particular be taken to be 2π. -/
public theorem diagonal_integral {T : ℝ} [Fact (0<T)] (c : ℕ × ℕ → ℂ)
    (hc : Summable (fun a => ‖c a‖)) (l : ℕ) :
    fourierCoeff (angular (T:=T) c) (-(l:ℤ)) = ∑' n, c (n,n+l) := by
  let F := fun (a : ℕ × ℕ) (t : AddCircle T) =>
    fourier (-(-(l:ℤ))) t * (c a * fourier ((a.1:ℤ)-a.2) t)
  have hi (a) : Integrable (F a) haarAddCircle :=
    (show Continuous (F a) by unfold F;fun_prop).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hs : Summable (fun a => ∫ t, ‖F a t‖ ∂haarAddCircle) := by
    simpa [F,norm_mul,fourier_apply,Circle.norm_coe] using hc
  have he (a : ℕ × ℕ) : (∫ t, F a t ∂haarAddCircle) =
      if a.2 = a.1+l then c a else 0 := by
    change fourierCoeff (T:=T) (fun θ => c a * fourier ((a.1:ℤ)-a.2) θ) (-(l:ℤ)) = _
    rw [fourierCoeff.const_mul,fourierCoeff_fourier]
    by_cases hh : a.2 = a.1+l
    · simp [hh]
    · simp [hh,show -(l:ℤ) ≠ (a.1:ℤ)-a.2 by omega]
  have hx : Function.Injective (fun n => (n,n+l)) := fun _ _ h => congrArg Prod.fst h
  let g (a : ℕ × ℕ) := if a.2 = a.1+l then c a else 0
  have hg : Function.support g ⊆ Set.range (fun n => (n,n+l)) := by
    rintro ⟨i,j⟩ hij
    by_cases h : j=i+l
    · exact ⟨i,Prod.ext rfl h.symm⟩
    · simp [Function.mem_support,g,h] at hij
  simp only [fourierCoeff,angular,smul_eq_mul,← tsum_mul_left]
  change ∫ t, ∑' a, F a t ∂haarAddCircle = _
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [he]
  exact (hx.tsum_eq hg).symm.trans (by simp [g])

end
end QatlibQuantumMeasurement.Papers.DispPhoton09
