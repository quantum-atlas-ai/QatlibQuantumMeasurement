module

public import QatlibQuantumMeasurement.Papers.AdaptCompQST18.AdaptiveCompressedTomography
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Algebra.Star.Pi

/-!
# Positivity and the width monotone for adaptive tomography

Appendices A and B of arXiv:1812.05289v1. The support reduction is valid
before any further bases have been selected. An additional system must be
injective on the remaining supported, hollow perturbations to imply
uniqueness by the linear argument in Appendix A.
-/

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.AdaptCompQST18

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A zero eigenbasis probability of a positive estimate annihilates the
entire corresponding row and column, including cross-support entries. -/
public theorem support_reduction_eqA2 {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    {i : ι} (h : A i i = 0) : ∀ j, A j i = 0 ∧ A i j = 0 := by
  have hz : A *ᵥ Pi.single i 1 = 0 := by
    apply ha.dotProduct_mulVec_zero_iff.mp
    rw [← Pi.single_star, star_one, single_dotProduct, mulVec_single_one]
    simp [h]
  rw [mulVec_single_one] at hz
  intro j
  have hj : A j i = 0 := congrFun hz j
  exact ⟨hj, by rw [← ha.isHermitian.apply i j]; simp [hj]⟩

/-- For a rank-one target a single measurement in its eigenbasis gives the
unique positive estimate, as asserted immediately after Eq. (A2). -/
public theorem pure_eigenbasis_unique (i : ι) {A : Matrix ι ι ℂ} (ha : A.PosSemidef)
    (hp : ∀ j, A j j = if j = i then 1 else 0) :
    A = Matrix.single i i 1 := by
  ext j k
  by_cases hj : j = i
  · subst j
    by_cases hk : k = i
    · subst k
      simp [hp]
    · have hz := (support_reduction_eqA2 ha (by rw [hp k, ite_eq_right hk]) i).1
      simp [hz, Ne.symm hk]
  · have hz := (support_reduction_eqA2 ha (by rw [hp j, ite_eq_right hj]) k).2
    simp [hz, Ne.symm hj]

/-- The uniqueness step of Appendix A under injectivity of the equations on
the remaining real parameter space. The equations need only be separating
on supported Hermitian perturbations with zero diagonal. -/
public theorem supported_equations_unique {J : Type*}
    (p : ι → ℂ) (basis : J → Matrix ι ι ℂ)
    (hinj : ∀ B : Matrix ι ι ℂ, B.IsHermitian → (∀ i, B i i = 0) →
      (∀ i, p i = 0 → ∀ j, B j i = 0 ∧ B i j = 0) →
      (∀ k, (basis k * B).trace = 0) → B = 0)
    (A D : Matrix ι ι ℂ) (ha : A.PosSemidef) (hd : D.PosSemidef)
    (hpa : ∀ i, A i i = p i) (hpd : ∀ i, D i i = p i)
    (he : ∀ k, (basis k * A).trace = (basis k * D).trace) :
    A = D := by
  apply sub_eq_zero.mp
  refine hinj (A - D) (ha.isHermitian.sub hd.isHermitian) (fun i => ?_) (fun i hi j => ?_) ?_
  · simp [hpa, hpd]
  · obtain ⟨h₁, h₂⟩ := support_reduction_eqA2 ha ((hpa i).trans hi) j
    obtain ⟨h₃, h₄⟩ := support_reduction_eqA2 hd ((hpd i).trans hi) j
    simp [h₁, h₂, h₃, h₄]
  · intro k
    rw [Matrix.mul_sub, Matrix.trace_sub, he, sub_self]

/-- The equation count in Appendix A is the least number of additional
groups of d−1 scalar equations with capacity at least r²−r. This arithmetic
criterion alone says nothing about linear independence after restriction. -/
public theorem setting_count_iff (d r m : ℕ) (hd : 1 < d) :
    kZero d r ≤ m + 1 ↔ r * (r - 1) ≤ m * (d - 1) := by
  unfold kZero paramCount ceilDiv
  rw [Nat.add_le_add_iff_right, Nat.le_iff_lt_add_one, Nat.div_lt_iff_lt_mul (by omega),
    Nat.add_mul, one_mul]
  omega

/-- Noiseless nesting in Appendix B implies nonincreasing width. A strict
drop certifies a strict inclusion whenever both extrema are attained. -/
public theorem width_on_nested_data {X : Type*} {C D : Set X} {f : X → ℝ}
    {u v w z b : ℝ} (hb : 0 < b) (hd : D ⊆ C)
    (hu : IsGreatest (f '' C) u) (hv : IsLeast (f '' C) v)
    (hw : IsGreatest (f '' D) w) (hz : IsLeast (f '' D) z)
    (huv : u - v ≤ b) :
    0 ≤ (w - z) / b ∧ (w - z) / b ≤ (u - v) / b ∧ (u - v) / b ≤ 1 ∧
      ((w - z) / b < (u - v) / b → D ⊂ C) := by
  have hsub : f '' D ⊆ f '' C := Set.image_mono hd
  have h₁ := hu.2 (hsub hw.1)
  have h₂ := hv.2 (hsub hz.1)
  refine ⟨div_nonneg (sub_nonneg.mpr (hw.2 hz.1)) hb.le,
    div_le_div_of_nonneg_right (sub_le_sub h₁ h₂) hb.le, (div_le_one hb).mpr huv, ?_⟩
  intro he
  refine ⟨hd, fun h => ?_⟩
  have hh : f '' C ⊆ f '' D := Set.image_mono h
  exact he.not_ge (div_le_div_of_nonneg_right
    (sub_le_sub (hw.2 (hh hu.1)) (hz.2 (hh hv.1))) hb.le)

end QatlibQuantumMeasurement.Papers.AdaptCompQST18
