module

public import QatlibQuantumMeasurement.Papers.TimeDomain20.TimeDomainQST
public import QatlibQuantumMeasurement.Papers.DynDecohQST20.DistinctTimes
import QatlibQuantumMeasurement.Papers.Saini25.Tangent
public import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! ## Time inversion in Theorems 1–4

The common family (13), (21), (29) is an invertible recombination of a
constant and exponentials. Injectivity for arbitrary distinct times uses
the zero-count result proved for decaying modes.
-/

@[expose] public section
open Matrix
open QatlibQuantumMeasurement.Papers.DynDecohQST20
namespace QatlibQuantumMeasurement.Papers.TimeDomain20
noncomputable section

variable {n d k : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- Section III, after (10). A spanning virtual family gives state recovery. -/
theorem from_span {ι : Type*} [Fintype ι]
    (P : Matrix (Fin k) (Fin k) ℝ) (U : Fin k → M) (E : ι → M)
    (hp : P.det ≠ 0) (he : ∀ i, (E i).IsHermitian)
    (hs : Submodule.span ℂ (Set.range (fun p : ι × Fin k => virtualEffect U (E p.1) p.2)) = ⊤)
    {X Y : M} (hx : X.IsHermitian) (hy : Y.IsHermitian)
    (h : ∀ i, sampledReadout P U (E i) X = sampledReadout P U (E i) Y) : X = Y := by
  have hz (i : ι) (j : Fin k) :
      (virtualEffect U (E i) j * X).trace = (virtualEffect U (E i) j * Y).trace := by
    have hh := congrArg (P⁻¹.mulVec) (h i)
    rw [recover_virtual _ _ _ _ hp,recover_virtual _ _ _ _ hp] at hh
    have hi : (virtualEffect U (E i) j).IsHermitian :=
      isHermitian_conjTranspose_mul_mul _ (he i)
    exact Complex.ext (congrFun hh j) (by
      rw [Saini25.trace_product_im_zero hx hi,Saini25.trace_product_im_zero hy hi])
  apply Matrix.ext_iff_trace_mul_left.mpr
  intro A
  obtain ⟨c,hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ
    (v:=fun p : ι × Fin k => virtualEffect U (E p.1) p.2) (x:=A)).mp (by rw [hs];trivial)
  rw [← hc]
  simp [Finset.sum_mul,trace_sum,hz]

/-- One fixed effect sampled according to (13), (21) or (29). The vector x
contains the expectations of the conjugated effects, identity first. -/
def sample (a : Fin n → ℝ) (x : Fin (n+1) → ℂ) (s : ℝ) : ℂ :=
  ((1 + ∑ i, (decayFactor (a i) s : ℂ)) * x 0 +
    ∑ i, (1 - (decayFactor (a i) s : ℂ)) * x i.succ) / ((n:ℂ)+1)

private def modes (x : Fin (n+1) → ℂ) : Fin (n+1) → ℂ :=
  Fin.cons (∑ i, x i) (fun i => x 0 - x i.succ)

private theorem express (a : Fin n → ℝ) (x : Fin (n+1) → ℂ) (s : ℝ) :
    sample a x s = reading (Fin.cons 0 a) (modes x) s / ((n:ℂ)+1) := by
  rw [reading, Fin.sum_univ_succ]
  simp only [modes, Fin.cons_zero, Fin.cons_succ, decayFactor, zero_mul, neg_zero, Real.exp_zero,
    Complex.ofReal_one, mul_one, sample, sub_mul, add_mul, one_mul, Finset.sum_sub_distrib,
    Finset.sum_mul]
  rw [Fin.sum_univ_succ x]
  simp only [mul_comm]
  ring

/-- The three models require 2, 4 and 9 distinct times respectively. -/
theorem time_inverse {a : Fin n → ℝ} (ha : Function.Injective a) (hp : ∀ i, 0 < a i)
    {t : Fin (n+1) → ℝ} (ht : Function.Injective t) {x y : Fin (n+1) → ℂ}
    (h : ∀ j, sample a x (t j) = sample a y (t j)) : x = y := by
  have he : modes x = modes y := by
    apply distinct_samples ht (with_constant ha hp)
    intro j
    apply (div_left_inj' (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)).mp
    rw [← express, ← express,h]
  have hz : (∑ i, x i) = ∑ i, y i := by simpa [modes] using congrFun he 0
  have hi (i : Fin n) : x 0 - x i.succ = y 0 - y i.succ := by
    simpa [modes] using congrFun he i.succ
  have hsum := Finset.sum_congr (rfl : (Finset.univ : Finset (Fin n)) = _) (fun i _ => hi i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  rw [Fin.sum_univ_succ,Fin.sum_univ_succ] at hz
  have h0 : x 0 = y 0 := by
    apply mul_left_cancel₀ (show (n:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero n)
    linear_combination hz + hsum
  funext j
  refine Fin.cases h0 (fun i => ?_) j
  exact (sub_right_inj.mp (by rw [h0] at hi; exact hi i : y 0 - x i.succ = y 0 - y i.succ))

end
end QatlibQuantumMeasurement.Papers.TimeDomain20
