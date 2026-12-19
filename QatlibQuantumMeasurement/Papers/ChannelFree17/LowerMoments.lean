module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.Receiver
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Lemma 1 and the number of receivers

Summing the one-site matrix elements gives the preceding copy moment.
For a broadcast mixture, tracing out any number of additional factors
of each unit guess leaves the same single-receiver state.
-/

open scoped ComplexConjugate InnerProductSpace
open QatlibQuantumMeasurement.Papers.ChrRenner12

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

variable {ι J : Type*} [Fintype ι] [Fintype J]
local notation "V" => EuclideanSpace ℂ ι

/-- Lemma 1, the lowering step (5) for arbitrary copy count. -/
public theorem lower_css [Nonempty ι] (m : ℕ) (w : J → ℝ) (v : J → V)
    (hv : ∀ j, ‖v j‖ = 1) (hs : isCSS (m+1) w v) : isCSS m w v := by
  classical
  rw [css_iff_diagonal]
  intro x hx
  let e := EuclideanSpace.basisFun ι ℂ
  have tr (u : V) (hu : ‖u‖ = 1) :
      ∑ i, ⟪e i,u⟫_ℂ * ⟪u,e i⟫_ℂ = 1 := by
    simpa only [mul_comm, inner_self_eq_norm_sq_to_K, hu, RCLike.ofReal_one, one_pow] using
      e.sum_inner_mul_inner u u
  have hdiag (i : ι) : ⟪e i, e i⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, e.orthonormal.1 i, RCLike.ofReal_one, one_pow]
  have h := congrArg (fun f : ι → ℂ => ∑ i, f i)
    (funext fun i => receiver_dyad_eq12 m w v hs x x (e i) (e i))
  have hxx : ⟪x,x⟫_ℂ = 1 := by rw [inner_self_eq_norm_sq_to_K, hx, RCLike.ofReal_one, one_pow]
  simp only [hxx,one_pow,mul_one,hdiag] at h
  rw [← Finset.mul_sum, Finset.sum_comm, ← Finset.sum_div, Finset.sum_add_distrib] at h
  have hsum (u : V) (hu : ‖u‖ = 1) (c : ℂ) :
      ∑ i, c * ⟪e i,u⟫_ℂ * ⟪u,e i⟫_ℂ = c := by
    simp only [mul_assoc, ← Finset.mul_sum, tr u hu, mul_one]
  have hd : 0 < Fintype.card ι := Fintype.card_pos
  have hn : (m:ℂ)+Fintype.card ι ≠ 0 := by exact_mod_cast (show m + Fintype.card ι ≠ 0 by omega)
  simp only [hsum x hx, fun j => hsum (v j) (hv j), Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, div_self hn] at h
  have hh (j) : ⟪x,v j⟫_ℂ = conj ⟪v j,x⟫_ℂ := (inner_conj_symm _ _).symm
  simp only [hh,mul_assoc,← mul_pow,Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  apply Complex.ofReal_injective
  have hD : (copyDim m (Fintype.card ι):ℂ) ≠ 0 := by
    have : 0 < copyDim m (Fintype.card ι) := by
      unfold copyDim
      exact_mod_cast Nat.choose_pos (by omega)
    exact_mod_cast this.ne'
  apply mul_left_cancel₀ hD
  rw [Complex.ofReal_inv,mul_inv_cancel₀ hD]
  simpa only [Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_pow] using h

/-- The reduced matrix element is independent of the number n of
additional receivers, including zero additional receivers. -/
public theorem broadcast_marginal (n : ℕ) (p : J → ℝ) (v : J → V)
    (hv : ∀ j, ‖v j‖ = 1) (r u : V) :
    ∑ k : Fin n → ι, ∑ j, (p j:ℂ) * ⟪r, v j⟫_ℂ * ⟪v j,u⟫_ℂ *
      (tensorPower n (v j) k * conj (tensorPower n (v j) k)) =
      ∑ j, (p j:ℂ) * ⟪r, v j⟫_ℂ * ⟪v j,u⟫_ℂ := by
  classical
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.mul_sum]
  have h := power_inner n (v j) (v j)
  rw [Submodule.coe_inner, inner_self_eq_norm_sq_to_K (v j), hv,
    RCLike.ofReal_one, one_pow, PiLp.inner_apply] at h
  simp only [RCLike.inner_apply, coherent] at h
  rw [h,one_pow,mul_one]

end QatlibQuantumMeasurement.Papers.ChannelFree17
