module

public import QatlibQuantumMeasurement.Papers.DynDecohQST20.DynamicTomography
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Data.Finset.Sort

/-!
# Sampling of the decaying modes in arXiv:2001.08167v1

Theorems 1–3 ask for distinct instants. Equally spaced samples in the
determinant computations are sufficient, but arbitrary distinct samples
work as well. Dividing out a first exponential and applying Rolle's
theorem reduces the number of modes and the number of zeros together.
-/

namespace QatlibQuantumMeasurement.Papers.DynDecohQST20

private theorem zeros {n : ℕ} {t : Fin n → ℝ} (ht : StrictMono t)
    {a : Fin n → ℝ} (ha : Function.Injective a) (x : Fin n → ℝ)
    (hx : ∀ k, ∑ i, x i * Real.exp (a i * t k) = 0) : ∀ i, x i = 0 := by
  induction n with
  | zero => exact fun i => Fin.elim0 i
  | succ n ih =>
    let b (i : Fin n) := a i.succ - a 0
    let y (i : Fin n) := x i.succ * b i
    let f (r : ℝ) := x 0 + ∑ i : Fin n, x i.succ * Real.exp (b i * r)
    let g (r : ℝ) := ∑ i : Fin n, y i * Real.exp (b i * r)
    have hd (r : ℝ) : HasDerivAt f (g r) r := by
      apply HasDerivAt.const_add
      apply HasDerivAt.fun_sum
      intro i _
      convert (((hasDerivAt_id' r).const_mul (b i)).exp.const_mul (x i.succ)) using 1
      dsimp [y]
      ring
    have hf (k : Fin (n+1)) : f (t k) = 0 := by
      have h := hx k
      rw [Fin.sum_univ_succ] at h
      refine (mul_eq_zero.mp (show f (t k) * Real.exp (a 0 * t k) = 0 from ?_)).resolve_right (Real.exp_pos _).ne'
      unfold f
      rw [add_mul, Finset.sum_mul]
      refine Eq.trans (congrArg (_ + ·) (Finset.sum_congr rfl fun i _ => ?_)) h
      rw [mul_assoc, ← Real.exp_add, show b i * t k + a 0 * t k = a i.succ * t k by
        unfold b; ring]
    have he (k : Fin n) : ∃ u ∈ Set.Ioo (t k.castSucc) (t k.succ), g u = 0 :=
      exists_hasDerivAt_eq_zero (ht Fin.castSucc_lt_succ)
        (fun r _ => (hd r).continuousAt.continuousWithinAt)
        ((hf _).trans (hf _).symm) (fun r _ => hd r)
    choose u hu hz using he
    have hu' : StrictMono u := by
      intro i j hij
      exact lt_of_lt_of_le (hu i).2 (le_trans
        (ht.monotone (Fin.succ_le_castSucc_iff.mpr hij)) (hu j).1.le)
    have hb : Function.Injective b := by
      intro i j hij
      exact Fin.succ_injective _ (ha (sub_left_inj.mp hij))
    have hy := ih hu' hb y hz
    have htail (i : Fin n) : x i.succ = 0 :=
      (mul_eq_zero.mp (hy i)).resolve_right (sub_ne_zero.mpr (ha.ne (Fin.succ_ne_zero i)))
    intro i
    cases i using Fin.cases with
    | zero =>
      have h := hx 0
      rw [Fin.sum_univ_succ] at h
      simp [htail,(Real.exp_pos _).ne'] at h
      exact h
    | succ i => exact htail i

private theorem sampled_zero {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    {a : Fin n → ℝ} (ha : Function.Injective a) (x : Fin n → ℝ)
    (hx : ∀ k, ∑ i, x i * decayFactor (a i) (t k) = 0) : ∀ i, x i = 0 := by
  let S := Finset.univ.image t
  have hs : S.card = n := by rw [Finset.card_image_of_injective _ ht]; simp
  apply zeros (S.orderEmbOfFin hs).strictMono
    (a := fun i => -a i) (fun i j hij => ha (neg_injective hij)) x
  intro k
  obtain ⟨j,_,hj⟩ := Finset.mem_image.mp (S.orderEmbOfFin_mem hs k)
  simpa [decayFactor, hj] using hx j

/-- The sampled mean as a sum of modes, including rate zero for the
constant term. -/
@[expose] public noncomputable def reading {n : ℕ} (a : Fin n → ℝ)
    (x : Fin n → ℂ) (t : ℝ) : ℂ := ∑ i, x i * (decayFactor (a i) t : ℂ)

/-- Invertibility of the sampling step in (22), (36) and (44), for
distinct rates and any distinct measurement times, in any order. -/
public theorem distinct_samples {n : ℕ} {t : Fin n → ℝ} (ht : Function.Injective t)
    {a : Fin n → ℝ} (ha : Function.Injective a) {x y : Fin n → ℂ}
    (h : ∀ k, reading a x (t k) = reading a y (t k)) : x = y := by
  have hr := sampled_zero ht ha (fun i => (x i).re - (y i).re) (fun k => by
    simpa [reading,Complex.re_sum,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      using congrArg Complex.re (h k))
  have hi := sampled_zero ht ha (fun i => (x i).im - (y i).im) (fun k => by
    simpa [reading,Complex.im_sum,sub_mul,Finset.sum_sub_distrib,sub_eq_zero]
      using congrArg Complex.im (h k))
  exact funext fun i => Complex.ext (sub_eq_zero.mp (hr i)) (sub_eq_zero.mp (hi i))

/-- The time-independent mode is distinct from every decaying mode. -/
public theorem with_constant {n : ℕ} {a : Fin n → ℝ} (ha : Function.Injective a)
    (hp : ∀ i, 0 < a i) : Function.Injective (Fin.cons (0 : ℝ) a : Fin (n+1) → ℝ) := by
  apply Fin.cons_injective_iff.mpr
  exact ⟨fun ⟨i,h⟩ => (hp i).ne' h,ha⟩

end QatlibQuantumMeasurement.Papers.DynDecohQST20
