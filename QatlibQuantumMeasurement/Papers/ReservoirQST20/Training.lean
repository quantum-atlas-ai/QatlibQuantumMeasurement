module

public import QatlibQuantumMeasurement.Papers.ReservoirQST20.ReservoirReadout
public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.Data.Fintype.Option
public import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.Ring

/-! ## What the affine training argument establishes in (6)–(8)

The readout index can include both a site and a measurement time.
The exact calibration equation is kept explicit. In particular, the
number of sites alone does not guarantee independent readouts.
-/

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.ReservoirQST20
open Matrix
open scoped ComplexOrder
noncomputable section
variable {d k r : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- The two input effects for occupation and vacancy form a POVM. -/
theorem occupation (K : Fin k → Matrix (Fin r) (Fin d) ℂ)
    (ht : ∑ a, (K a)ᴴ * K a = 1) {N : Matrix (Fin r) (Fin r) ℂ}
    (hN : N.PosSemidef) (hc : (1-N).PosSemidef) :
    (inputEffect K N).PosSemidef ∧ (inputEffect K (1-N)).PosSemidef ∧
    inputEffect K N + inputEffect K (1-N) = 1 := by
  refine ⟨inputEffect_posSemidef K hN,inputEffect_posSemidef K hc,?_⟩
  simp [inputEffect,Matrix.mul_sub,Matrix.sub_mul,Finset.sum_sub_distrib,ht]

variable {ι α : Type*} [Fintype ι]

def signals (E : α → M) (X : M) : α → ℝ := fun j => (X * E j).trace.re

/-- From the exact training equations the affine map recovers every
trace-one input in the real span, with signed coordinates allowed. -/
theorem exact_fit (E : α → M) (T : ι → M) (hT : ∀ i, (T i).trace = 1)
    (W : (α → ℝ) →ₗ[ℝ] M) (b : M) (fit : ∀ i, W (signals E (T i)) + b = T i)
    (X : M) (hX : X.trace = 1) (hx : X ∈ Submodule.span ℝ (Set.range T)) :
    W (signals E X) + b = X := by
  obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hx
  have hc : ∑ i, c i = 1 := by
    have he := congrArg Complex.re hX
    simpa [trace_sum,trace_smul,hT,Complex.re_sum] using he
  have lin : signals E (∑ i, c i • T i) = ∑ i, c i • signals E (T i) := by
    ext j
    simp [signals, Matrix.sum_mul,trace_sum,trace_smul,Complex.re_sum]
  rw [lin, map_sum]
  calc
    _ = ∑ i, c i • (W (signals E (T i)) + b) := by
      simp [smul_add, Finset.sum_add_distrib, ← Finset.sum_smul, hc]
    _ = _ := by simp_rw [fit]

/-- With D² independent training targets, the augmented vectors of
occupation measurements must themselves be independent. -/
theorem multiplex_bound {N m : ℕ} (T : Fin (d^2) → M) (hi : LinearIndependent ℝ T)
    (v : Fin (d^2) → (Fin N × Fin m) → ℝ)
    (W : ((Fin N × Fin m) → ℝ) →ₗ[ℝ] M) (b : M) (fit : ∀ i, W (v i) + b = T i) :
    d^2 - 1 ≤ N * m := by
  let L : (Option (Fin N × Fin m) → ℝ) →ₗ[ℝ] M :=
    { toFun := fun x => W (x ∘ some) + x none • b
      map_add' := by
        intro x y
        change W ((x ∘ some)+(y ∘ some)) + (x none+y none) • b = _
        rw [map_add, add_smul]
        abel
      map_smul' := by
        intro c x
        change W (c • (x ∘ some)) + (c * x none) • b =
          c • (W (x ∘ some) + x none • b)
        rw [map_smul,mul_smul,smul_add] }
  let aug (i : Fin (d^2)) : Option (Fin N × Fin m) → ℝ := fun a => a.elim 1 (v i)
  have eq : L ∘ aug = T := by
    funext i
    change W (v i) + (1:ℝ) • b = T i
    rw [one_smul,fit]
  have hh : LinearIndependent ℝ aug := LinearIndependent.of_comp L (eq.symm ▸ hi)
  have h := hh.fintype_card_le_finrank
  simp at h
  omega

/-- To span all inputs represented in (6), at least D² training
matrices are necessary, even before imposing trace normalization. -/
theorem training_count (T : ι → M) (h : Submodule.span ℂ (Set.range T) = ⊤) :
    d^2 ≤ Fintype.card ι := by
  have hle := finrank_range_le_card (R := ℂ) T
  change Module.finrank ℂ ↥(Submodule.span ℂ (Set.range T)) ≤ Fintype.card ι at hle
  rw [h, finrank_top, Module.finrank_matrix] at hle
  simpa [pow_two] using hle

/-- With D² independent Hermitian probes, (6) applies to any input.
Averaging the complex expansion with its adjoint supplies real weights. -/
theorem generalization [NeZero d] (E : α → M) (T : Fin (d^2) → M)
    (hi : LinearIndependent ℂ T) (hh : ∀ i, (T i).IsHermitian)
    (ht : ∀ i, (T i).trace = 1)
    (W : (α → ℝ) →ₗ[ℝ] M) (b : M) (fit : ∀ i, W (signals E (T i)) + b = T i)
    (X : M) (hX : X.trace = 1) (hx : X.IsHermitian) : W (signals E X) + b = X := by
  have hs := hi.span_eq_top_of_card_eq_finrank (by simp [Module.finrank_matrix,pow_two])
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v:=T) (x:=X)).mp
    (by rw [hs];trivial)
  have hstar : ∑ i, star (c i) • T i = X := by
    have h := congrArg Matrix.conjTranspose hc
    simpa only [conjTranspose_sum,conjTranspose_smul,fun i => (hh i).eq,hx.eq] using h
  refine exact_fit E T ht W b fit X hX ?_
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mpr
  refine ⟨fun i => (c i).re, ?_⟩
  have eq (i) : (c i).re • T i = ((2:ℂ)⁻¹) • (c i • T i + star (c i) • T i) := by
    rw [← add_smul, smul_smul, Complex.star_def, Complex.add_conj]
    ext j k
    simp [Complex.real_smul]
  simp_rw [eq]
  rw [← Finset.smul_sum, Finset.sum_add_distrib, hc,hstar,← two_smul ℂ,
    inv_smul_smul₀ (by norm_num : (2:ℂ) ≠ 0)]

/-- Solvability of the exact training equations (7) when the measured
vectors together with the constant column are independent. -/
theorem solve_training (T : ι → M) (v : ι → α → ℝ)
    (hi : LinearIndependent ℝ (fun i (a : Option α) => a.elim 1 (v i))) :
    ∃ (W : (α → ℝ) →ₗ[ℝ] M) (b : M), ∀ i, W (v i) + b = T i := by
  classical
  let e (i : ι) (a : Option α) := a.elim (1:ℝ) (v i)
  obtain ⟨P,hP⟩ := (Fintype.linearCombination ℝ e).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (linearIndependent_iff_injective_fintypeLinearCombination.mp hi))
  let A := (Fintype.linearCombination ℝ T).comp P
  let L : (α → ℝ) →ₗ[ℝ] (Option α → ℝ) :=
    { toFun := fun x a => a.elim 0 x
      map_add' := by intro x y; ext a; cases a <;> simp
      map_smul' := by intro x y; ext a; cases a <;> simp }
  let c : Option α → ℝ := fun a => a.elim 1 (fun _ => 0)
  refine ⟨A.comp L, A c, fun i => ?_⟩
  have he : L (v i) + c = e i := by
    ext a
    cases a <;> simp [e,L,c]
  have hu := LinearMap.congr_fun hP (Pi.single i 1)
  rw [LinearMap.comp_apply, Fintype.linearCombination_apply_single, one_smul,
    LinearMap.id_apply] at hu
  rw [LinearMap.comp_apply, ← map_add, he]
  exact (show (Fintype.linearCombination ℝ T) (P (e i)) = T i by
    rw [hu,Fintype.linearCombination_apply_single,one_smul])

end
end QatlibQuantumMeasurement.Papers.ReservoirQST20
