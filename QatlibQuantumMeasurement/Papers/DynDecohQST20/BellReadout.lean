module

public import QatlibQuantumMeasurement.Papers.DynDecohQST20.Observables
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Three readings of one observable on Bell mixtures

The order in (38) is Φ+, Φ−, Ψ+, Ψ−. The convention here is
Ψ± = (|01⟩ ± |10⟩)/√2. With that convention the 23 coherence is
half the probability of Ψ+ minus half the probability of Ψ−.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

@[expose] public section

/-- Eq. (38) in computational coordinates. -/
noncomputable def bell (p q r : ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let a : ℂ := (p+q : ℂ)/2
  let b : ℂ := (p-q : ℂ)/2
  let c : ℂ := (1-p-q : ℂ)/2
  let d : ℂ := (p+q+2*r-1 : ℂ)/2
  !![a,0,0,b; 0,c,d,0; 0,d,c,0; b,0,0,a]

/-- Bell projector of the equal superposition of two computational
labels with a relative sign. -/
noncomputable def bellProj (i j : Fin 4) (s : ℂ) : Matrix (Fin 4) (Fin 4) ℂ :=
  let v (k : Fin 4) := if k = i then invRoot 2 else if k = j then s * invRoot 2 else 0
  Matrix.of (fun k l => v k * star (v l))

theorem mixture_eq38 (p q r : ℝ) :
    bell p q r =
      (p : ℂ) • bellProj 0 3 1 + (q : ℂ) • bellProj 0 3 (-1) +
        (r : ℂ) • bellProj 1 2 1 + (1-p-q-r : ℂ) • bellProj 1 2 (-1) := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := fun h => by rw [h] at hs; norm_num at hs
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bell,bellProj,invRoot] <;>
    field_simp <;> rw [hs] <;> ring

/-- Observable (40). -/
noncomputable def obsBell : Matrix (Fin 4) (Fin 4) ℂ :=
  !![1,0,0,1; 0,-1,1,0; 0,1,0,0; 1,0,0,0]

theorem obsBell_hermitian : obsBell.IsHermitian := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [obsBell]

noncomputable def bellModes (p q r : ℝ) : Fin 3 → ℂ :=
  ![p+q-1/2, p-q, p+q+2*r-1]

/-- Eq. (42) with the Bell probabilities substituted directly. -/
theorem bell_signal (a : Fin 6 → ℝ) (t p q r : ℝ) :
    measureAt (multiplier4 a t) obsBell (bell p q r) =
      reading ![0,a 2,a 3] (bellModes p q r) t := by
  rw [mean_eq29]
  simp [modes4,edge,bell,obsBell,reading,bellModes,Fin.sum_univ_succ,decayFactor]
  ring

/-- Theorem 3 at three distinct times. No restrictions on rates other
than γ₃ and γ₄ enter the inversion of these data. -/
theorem theorem3_unique {a : Fin 6 → ℝ} (hp : 0 < a 2) (hq : 0 < a 3)
    (ha : a 2 ≠ a 3) {t : Fin 3 → ℝ} (ht : Function.Injective t)
    {p q r u v w : ℝ}
    (h : ∀ k, measureAt (multiplier4 a (t k)) obsBell (bell p q r) =
      measureAt (multiplier4 a (t k)) obsBell (bell u v w)) :
    p = u ∧ q = v ∧ r = w := by
  have hi : Function.Injective (![0,a 2,a 3] : Fin 3 → ℝ) := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [hp.ne,hp.ne',hq.ne,hq.ne',ha,ha.symm]
  simp only [bell_signal] at h
  have e := distinct_samples ht hi h
  have e₀ := congrArg Complex.re (congrFun e 0)
  have e₁ := congrArg Complex.re (congrFun e 1)
  have e₂ := congrArg Complex.re (congrFun e 2)
  norm_num [bellModes] at e₀ e₁ e₂
  exact ⟨by linarith,by linarith,by linarith⟩

end

end QatlibQuantumMeasurement.Papers.DynDecohQST20
