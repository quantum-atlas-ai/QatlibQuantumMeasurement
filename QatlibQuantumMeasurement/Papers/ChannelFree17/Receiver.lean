module

public import QatlibQuantumMeasurement.Papers.ChannelFree17.SymmetricMoments
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# A receiver's reduced state in Eq. (12)

Test the moment identity on a bra and a ket independently. One derivative
in each argument inserts the two free indices of a single output. This
works on every dyad |x⟩^m⟨y|^m, including off-diagonal ones.
-/

open scoped ComplexConjugate InnerProductSpace
open InnerProductSpace
open QatlibQuantumMeasurement.Papers.ChrRenner12

namespace QatlibQuantumMeasurement.Papers.ChannelFree17

variable {ι J : Type*} [Fintype ι] [Fintype J]
local notation "V" => EuclideanSpace ℂ ι

private theorem kernel_css (n : ℕ) (w : J → ℝ) (v : J → V) (hs : isCSS n w v) (x y : V) :
    ∑ j, (w j:ℂ) * ⟪v j,x⟫_ℂ ^ n * ⟪y,v j⟫_ℂ ^ n =
      (copyDim n (Fintype.card ι) : ℂ)⁻¹ * ⟪y,x⟫_ℂ ^ n := by
  have h := congrArg (fun A : Module.End ℂ (symmetricPower n ι) =>
    ⟪coherent n y, A (coherent n x)⟫_ℂ) hs
  simp only [powerMoment, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.id_apply,
    inner_sum, ContinuousLinearMap.coe_coe, rankOne_apply, power_inner] at h
  rw [inner_smul_right (coherent n y) (coherent n x) ((copyDim n (Fintype.card ι):ℂ)⁻¹),
    power_inner] at h
  refine Eq.trans ?_ h
  apply Finset.sum_congr rfl
  intro j _
  rw [inner_smul_right (coherent n y) (⟪v j,x⟫_ℂ ^ n • coherent n (v j)) (w j:ℂ),
    inner_smul_right (coherent n y) (coherent n (v j)) (⟪v j,x⟫_ℂ ^ n), power_inner, mul_assoc]

private theorem dPower (a b : ℂ) (m : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z*b) ^ (m+1)) (((m:ℂ)+1)*a^m*b) 0 := by
  simpa using! (((hasDerivAt_const (0:ℂ) a).add ((hasDerivAt_id' (0:ℂ)).mul_const b)).pow (m+1))

private theorem dAny (a b : ℂ) (m : ℕ) :
    HasDerivAt (fun z : ℂ => (a + z*b) ^ m) ((m:ℂ)*a^(m-1)*b) 0 := by
  simpa using! (((hasDerivAt_const (0:ℂ) a).add ((hasDerivAt_id' (0:ℂ)).mul_const b)).pow m)

private theorem dket (m : ℕ) (w : J → ℝ) (v : J → V) (hs : isCSS (m+1) w v) (x y u : V) :
    ∑ j, (w j:ℂ) * ⟪v j,x⟫_ℂ ^ m * ⟪v j,u⟫_ℂ * ⟪y,v j⟫_ℂ ^ (m+1) =
      (copyDim (m+1) (Fintype.card ι):ℂ)⁻¹ * ⟪y,x⟫_ℂ ^ m * ⟪y,u⟫_ℂ := by
  let D := (copyDim (m+1) (Fintype.card ι):ℂ)⁻¹
  have h (z : ℂ) := kernel_css _ w v hs (x + z • u) y
  simp only [inner_add_right, inner_smul_right] at h
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (((dPower ⟪v j,x⟫_ℂ ⟪v j,u⟫_ℂ m).const_mul (w j:ℂ)).mul_const (⟪y,v j⟫_ℂ ^ (m+1)))
  have hh := (dPower ⟪y,x⟫_ℂ ⟪y,u⟫_ℂ m).const_mul D
  have ht := hd.unique (by rw [funext h]; exact hh)
  apply mul_left_cancel₀ (show (m:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
  rw [Finset.mul_sum]
  convert ht using 1
  · apply Finset.sum_congr rfl
    intro j _
    ring
  · unfold D
    ring

/-- The one-site preparation map on every dyad of pure powers. The matrix
element between r and u is tested. The overlap to power m is the input trace
and the overlap to power m−1 contracts all but the first input tensor factor. -/
theorem receiver_dyad_eq12 [Nonempty ι] (m : ℕ) (w : J → ℝ) (v : J → V)
    (hs : isCSS (m+1) w v) (x y r u : V) :
    (copyDim m (Fintype.card ι):ℂ) *
      ∑ j, (w j:ℂ) * ⟪v j,x⟫_ℂ ^ m * ⟪y,v j⟫_ℂ ^ m * ⟪r,v j⟫_ℂ * ⟪v j,u⟫_ℂ =
      ((m:ℂ) * ⟪y,x⟫_ℂ ^ (m-1) * ⟪r,x⟫_ℂ * ⟪y,u⟫_ℂ + ⟪y,x⟫_ℂ ^ m * ⟪r,u⟫_ℂ) /
        (m+Fintype.card ι:ℂ) := by
  let D := (copyDim (m+1) (Fintype.card ι):ℂ)⁻¹
  have h (z : ℂ) := dket m w v hs x (y + conj z • r) u
  simp only [inner_add_left, inner_smul_left, starRingEnd_self_apply] at h
  have hd := HasDerivAt.fun_sum (u := Finset.univ) fun j (_ : j ∈ Finset.univ) =>
    (dPower ⟪y,v j⟫_ℂ ⟪r,v j⟫_ℂ m).const_mul ((w j:ℂ)*⟪v j,x⟫_ℂ ^ m*⟪v j,u⟫_ℂ)
  have hh := ((dAny ⟪y,x⟫_ℂ ⟪r,x⟫_ℂ m).const_mul D).mul
    ((hasDerivAt_const (0:ℂ) ⟪y,u⟫_ℂ).add ((hasDerivAt_id' (0:ℂ)).mul_const ⟪r,u⟫_ℂ))
  have ht := hd.unique (by rw [funext h]; exact hh)
  simp only [Pi.add_apply, zero_mul, zero_add, one_mul,
    add_zero] at ht
  let F := (m:ℂ) * ⟪y,x⟫_ℂ ^ (m-1) * ⟪r,x⟫_ℂ * ⟪y,u⟫_ℂ + ⟪y,x⟫_ℂ ^ m * ⟪r,u⟫_ℂ
  have hg : ((m:ℂ)+1) *
      ∑ j, (w j:ℂ) * ⟪v j,x⟫_ℂ ^ m * ⟪y,v j⟫_ℂ ^ m * ⟪r,v j⟫_ℂ * ⟪v j,u⟫_ℂ = D * F := by
    rw [Finset.mul_sum]
    convert ht using 1
    · apply Finset.sum_congr rfl
      intro j _
      ring
    · unfold F
      ring
  have hr : (copyDim m (Fintype.card ι):ℂ) * D = (m+1:ℂ)/(m+Fintype.card ι:ℂ) := by
    unfold D
    simpa only [Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_one, Complex.ofReal_natCast] using congrArg Complex.ofReal
      (copy_ratio m (Fintype.card ι) Fintype.card_pos)
  apply mul_left_cancel₀ (show (m:ℂ)+1 ≠ 0 by exact_mod_cast Nat.succ_ne_zero m)
  rw [mul_left_comm, hg, ← mul_assoc, hr]
  unfold F
  ring

end QatlibQuantumMeasurement.Papers.ChannelFree17
