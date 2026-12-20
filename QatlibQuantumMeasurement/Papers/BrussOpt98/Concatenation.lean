module

public import QatlibQuantumMeasurement.Papers.BrussOpt98.CloningLimit
public import QatlibQuantumMeasurement.Papers.FinitePureEst05.FiniteQuadrature
import Mathlib.Tactic.Module

/-! ## Estimation followed by preparation, and the reverse comparison

Work with the one-particle reduced operator of a universal procedure.
The copy expansion (12) may be signed. Positivity of the preparation
in (11) uses actual probabilities, unlike that linear expansion.
-/

@[expose] public section
open Filter Matrix Complex
open scoped ComplexOrder Topology
open QatlibQuantumMeasurement.Papers.FinitePureEst05
namespace QatlibQuantumMeasurement.Papers.BrussOpt98
noncomputable section
variable {d L : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "D" => TensorBasis (Fin d) (L+1)

def marginal (Y : Matrix D D ℂ) : M :=
  of fun i j => ∑ w : TensorBasis (Fin d) L, Y (Fin.cons i w) (Fin.cons j w)

/-- The single-copy marginal in (12), for arbitrary real coefficients. -/
theorem reduce_expansion (w : J → ℝ) (v : J → Fin d → ℂ)
    (hv : ∀ j, ∑ i, normSq (v j i) = 1) :
    marginal (∑ j, (w j : ℂ) • copyProjector (L+1) (v j)) =
      ∑ j, (w j : ℂ) • ketOperator (v j) := by
  ext a b
  simp only [marginal,Matrix.of_apply,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : ∑ u : TensorBasis (Fin d) L, ∏ i, v j (u i) * star (v j (u i)) = 1 := by
    simpa only [Matrix.trace,diag_apply,copyProjector_entry] using copyProjector_trace_one L _ (hv j)
  simp only [copyProjector_entry,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    ← Finset.mul_sum,he,mul_one]
  rfl

/-- A finite universal measurement and preparation produces a normalized
positive symmetric output with exactly the estimated one-site marginal. -/
theorem prepare (w : J → ℝ) (v : J → Fin d → ℂ)
    (hw : ∀ j, 0 ≤ w j) (hs : ∑ j, w j = 1) (hv : ∀ j, ∑ i, normSq (v j i) = 1) :
    let Y := ∑ j, (w j : ℂ) • copyProjector (L+1) (v j)
    Y.PosSemidef ∧ Y.trace = 1 ∧ symmetricProjector (Fin d) (L+1) * Y = Y ∧
    marginal Y = ∑ j, (w j : ℂ) • ketOperator (v j) := by
  intro Y
  refine ⟨?_,?_,?_,reduce_expansion w v hv⟩
  · exact Matrix.posSemidef_sum _ fun j _ =>
      (posSemidef_vecMulVec_self_star _).smul (show (0:ℂ) ≤ w j by exact_mod_cast hw j)
  · simp [Y,trace_sum,fun j => copyProjector_trace_one (L+1) _ (hv j),← Complex.ofReal_sum,hs]
  simp [Y,Matrix.mul_sum,symmetricProjector_mul_copy]

def shrink (r : ℝ) (X : M) : M := (r:ℂ) • X + ((1-r:ℝ)/d:ℂ) • (1:M)

/-- The reduced output of a linear second stage on (12) depends only
on the first marginal. Universal shrinking factors multiply. -/
theorem shrink_product (A : Matrix D D ℂ →ₗ[ℂ] M) (r t : ℝ)
    (w : J → ℝ) (v : J → Fin d → ℂ) (hs : ∑ j, w j = 1)
    (hv : ∀ j, ∑ i, normSq (v j i) = 1) (X : M)
    (hA : ∀ j, A (copyProjector (L+1) (v j)) = shrink t (ketOperator (v j)))
    (Y : Matrix D D ℂ) (hy : Y = ∑ j, (w j : ℂ) • copyProjector (L+1) (v j))
    (hX : marginal Y = shrink r X) :
    A Y = shrink t (marginal Y) ∧ A Y = shrink (r*t) X := by
  have hp : A Y = shrink t (marginal Y) := by
    rw [hy,reduce_expansion w v hv,map_sum]
    simp only [map_smul,hA,shrink,smul_add,Finset.sum_add_distrib]
    rw [← Finset.sum_smul, ← Complex.ofReal_sum,hs,ofReal_one,one_smul,Finset.smul_sum]
    simp only [smul_comm (t:ℂ)]
  refine ⟨hp,?_⟩
  rw [hp,hX]
  unfold shrink
  push_cast
  module

/-- Equations (11)–(16) from the operational comparison with the
optimal cloner and consistency of the second-stage estimator. -/
theorem optimum (N d F : ℝ) (h : N + d ≠ 0) (η : ℕ → ℝ)
    (hη : Tendsto η atTop (𝓝 1))
    (hprepare : ∀ᶠ L : ℕ in atTop, F ≤ cloningFidelity N L d)
    (hclone : ∀ᶠ L : ℕ in atTop, mixtureFidelity d (η L) (cloningFidelity N L d) ≤ F) :
    F = (N+1)/(N+d) := by
  have hc := (estimationFidelity_eq_limit_cloningFidelity N d h).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  have ha := ((tendsto_const_nhds (x := (1:ℝ))).sub hη).div_const d
  have hf := ha.add (hη.mul hc)
  simp only [Function.comp_def,sub_self,zero_div,one_mul,zero_add] at hf hc
  exact le_antisymm (ge_of_tendsto hc hprepare) (le_of_tendsto hf hclone)

end
end QatlibQuantumMeasurement.Papers.BrussOpt98
