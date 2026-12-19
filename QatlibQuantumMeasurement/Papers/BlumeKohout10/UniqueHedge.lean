module

public import QatlibQuantumMeasurement.Papers.BlumeKohout10.AddBetaPoints
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Uniqueness up to normalization in Appendix B

Restrict the competing hedge to each basis simplex. A single constant
works in all the simplices since every one contains the maximally mixed
state. No unitary invariance of the competitor is assumed.
-/

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.BlumeKohout10

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- The state with spectrum x in the chosen measurement basis. -/
@[expose] public noncomputable def inBasis (U : unitary M) (x : Fin d → ℝ) : M :=
  Unitary.conjStarAlgAut ℂ M U (diagonal fun i => (x i : ℂ))

private theorem center (U : unitary M) :
    inBasis U (fun _ => (d : ℝ)⁻¹) = ((d : ℂ)⁻¹) • (1 : M) := by
  have hm : diagonal (fun _ : Fin d => (((d : ℝ)⁻¹ : ℝ) : ℂ)) = (d : ℂ)⁻¹ • (1 : M) := by
    ext i j
    by_cases e : i = j <;> simp [e]
  rw [inBasis,hm,map_smul,map_one]

private theorem rewrite_score (g : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ)
    (n : Fin d → ℕ) (β : ℝ) :
    (g x - ∑ i, β * Real.log (x i)) + ∑ i, ((n i : ℝ)+β)*Real.log (x i) =
      g x + ∑ i, (n i : ℝ)*Real.log (x i) := by
  simp only [add_mul,Finset.sum_add_distrib]
  ring

/-- The measurement-independent smooth positive hedge reproducing Eq. (13)
equals a single positive constant times det^β on every full-rank state.
It suffices to assume the reported optimum beats the diagonal competitors
in each basis, using the log likelihood of Appendix B. -/
public theorem hedge_unique (hd : 0 < d) {β : ℝ} (hb : 0 < β) (h : M → ℝ)
    (hp : ∀ X : M, X.PosDef → X.trace = 1 → 0 < h X)
    (hc : ∀ (U : unitary M) x, Interior x →
      ContDiffAt ℝ 1 (fun p => Real.log (h (inBasis U p))) x)
    (hm : ∀ (U : unitary M) (n : Fin d → ℕ) x, Interior x →
      let y := addBetaEst (fun i => (n i : ℝ)) β
      Real.log (h (inBasis U x)) + ∑ i, (n i : ℝ)*Real.log (x i) ≤
        Real.log (h (inBasis U y)) + ∑ i, (n i : ℝ)*Real.log (y i)) :
    ∃ c : ℝ, 0 < c ∧ ∀ X : M, X.PosDef → X.trace = 1 → h X = c * X.det.re ^ β := by
  let u : Fin d → ℝ := fun _ => (d : ℝ)⁻¹
  have hu : Interior u :=
    ⟨fun _ => by unfold u; positivity, by simp [u,hd.ne']⟩
  let K := Real.log (h ((d : ℂ)⁻¹ • (1 : M))) - ∑ i, β * Real.log (u i)
  refine ⟨Real.exp K,Real.exp_pos _,fun X hx ht => ?_⟩
  let U := hx.isHermitian.eigenvectorUnitary
  let x := hx.isHermitian.eigenvalues
  have hs : inBasis U x = X := hx.isHermitian.spectral_theorem.symm
  have hx' : Interior x := by
    refine ⟨fun i => hx.eigenvalues_pos i,?_⟩
    have e := congrArg Complex.re (hx.isHermitian.trace_eq_sum_eigenvalues.symm.trans ht)
    simpa [Complex.re_sum] using e
  let G := fun p => Real.log (h (inBasis U p))
  let g := fun p => G p - ∑ i, β * Real.log (p i)
  have hg (p) (hpi : Interior p) : ContDiffAt ℝ 1 g p := by
    refine (hc U p hpi).sub ?_
    apply ContDiffAt.sum
    intro i _
    exact contDiffAt_const.mul ((contDiffAt_apply ℝ (fun _ : Fin d => ℝ) i p).log (hpi.1 i).ne')
  have hsimp : g x = g u := by
    apply simplex_constant hd hb hg _ hx' hu
    intro n p hpi
    unfold g
    rw [rewrite_score,rewrite_score]
    exact hm U n p hpi
  have hcenter : inBasis U u = (d : ℂ)⁻¹ • (1 : M) := center U
  have hlog : Real.log (h X) - ∑ i, β * Real.log (x i) = K := by
    unfold g G at hsimp
    rw [hs,hcenter] at hsimp
    exact hsimp
  have hdet : X.det.re = ∏ i, x i := by
    have e : X.det = ((∏ i, x i : ℝ) : ℂ) := by
      rw [hx.isHermitian.det_eq_prod_eigenvalues,Complex.ofReal_prod]
      rfl
    rw [e,Complex.ofReal_re]
  have hprod : 0 < ∏ i, x i := Finset.prod_pos (fun i _ => hx'.1 i)
  rw [hdet,Real.rpow_def_of_pos hprod,← Real.exp_add,← Real.exp_log (hp _ hx ht)]
  congr 1
  rw [Real.log_prod (fun i _ => (hx'.1 i).ne')]
  rw [← Finset.mul_sum] at hlog
  linarith

/-- Multiplication by a positive constant leaves all likelihood orderings
unchanged. Absolute equality of hedge functions requires a normalization. -/
public theorem rescaled_hedge {β : ℝ} {X : M} (hx : X.PosDef) :
    let h := fun A : M => A.det.re ^ β
    let g := fun A : M => 2 * h A
    g X ≠ h X ∧ ∀ (L : M → ℝ) (A B : M),
      (g A * L A ≤ g B * L B ↔ h A * L A ≤ h B * L B) := by
  intro h g
  have hpos : 0 < h X := Real.rpow_pos_of_pos (Complex.pos_iff.mp hx.det_pos).1 _
  refine ⟨by unfold g; linarith,fun L A B => ?_⟩
  unfold g
  rw [mul_assoc,mul_assoc 2]
  exact mul_le_mul_iff_right₀ (by norm_num : (0 : ℝ) < 2)

end QatlibQuantumMeasurement.Papers.BlumeKohout10
