module

public import QatlibQuantumMeasurement.Papers.HolevoQubit15.HolevoBound
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.LinearCombination

/-!
# The optimization in Theorem I.1

Lemma III.3 is a quadratic minimization with an absolute affine
penalty. Completing the square gives a supporting affine lower
bound which is tight at the stated optimizer, including b = 0.
-/

open Matrix

namespace QatlibQuantumMeasurement.Papers.HolevoQubit15

local notation "V" => Fin 2 → ℝ
local notation "M" => Matrix (Fin 2) (Fin 2) ℝ

public def cost (A : M) (b : V) (c : ℝ) (x : V) :=
  x ⬝ᵥ (A *ᵥ x) + 2 * |b ⬝ᵥ x + c|

private theorem supporting {A : M} (hA : A.PosDef) {b y : V} (hy : A *ᵥ y = b)
    (c k : ℝ) (hk : |k| ≤ 1) (x : V) :
    2*k*c-k^2*(b ⬝ᵥ y) ≤ cost A b c x := by
  have h : 0 ≤ (x + k • y) ⬝ᵥ (A *ᵥ (x + k • y)) := by
    simpa using hA.posSemidef.dotProduct_mulVec_nonneg (x + k • y)
  have ht : Aᵀ = A := by simpa using hA.isHermitian.eq
  have hs : y ⬝ᵥ (A *ᵥ x) = x ⬝ᵥ b := by
    have h' := dotProduct_transpose_mulVec A x y
    rwa [ht, hy, eq_comm] at h'
  rw [mulVec_add, mulVec_smul, hy, add_dotProduct, dotProduct_add, dotProduct_add,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul, hs,
    dotProduct_comm x b, dotProduct_comm y b] at h
  simp only [smul_eq_mul] at h
  have hp : k * (b ⬝ᵥ x + c) ≤ |b ⬝ᵥ x + c| :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) hk)
  unfold cost
  linarith

private theorem cost_ray {A : M} {b y : V} (hy : A *ᵥ y = b) (c k : ℝ) :
    cost A b c ((-k) • y) = k^2*(b ⬝ᵥ y) + 2*|c-k*(b ⬝ᵥ y)| := by
  rw [cost, mulVec_smul, hy, smul_dotProduct, dotProduct_smul, dotProduct_smul,
    dotProduct_comm y b]
  simp only [smul_eq_mul]
  rw [show -k * (b ⬝ᵥ y) + c = c-k*(b ⬝ᵥ y) by ring]
  ring

/-- Eqs. (54)–(56). The first branch chooses the negative sign for
positive c and the opposite sign for negative c. At c=b=0 both give zero. -/
public theorem quadratic_minimum (A : M) (hA : A.PosDef) (b : V) (c : ℝ) :
    let y := A⁻¹ *ᵥ b
    let a := b ⬝ᵥ y
    let k := if a ≤ |c| then (if 0 ≤ c then (1:ℝ) else -1) else c/a
    let t := if a ≤ |c| then 2*|c|-a else c^2/a
    0 ≤ a ∧ cost A b c ((-k) • y) = t ∧ IsLeast (Set.range (cost A b c)) t := by
  intro y a k t
  have hy : A *ᵥ y = b := by
    rw [show y = A⁻¹ *ᵥ b from rfl, mulVec_mulVec,
      mul_nonsing_inv A (isUnit_iff_ne_zero.mpr hA.det_pos.ne'), one_mulVec]
  have ha : 0 ≤ a := by
    have h := hA.posSemidef.dotProduct_mulVec_nonneg y
    rw [hy] at h
    simpa [a, dotProduct_comm] using h
  have hk : |k| ≤ 1 ∧ k^2*a+2*|c-k*a|=t ∧ 2*k*c-k^2*a=t := by
    unfold k t
    split
    next h =>
      split
      next hc =>
        rw [abs_of_nonneg hc] at h ⊢
        rw [one_mul, abs_of_nonneg (sub_nonneg.mpr h)]
        exact ⟨by norm_num, by ring, by ring⟩
      next hc =>
        rw [abs_of_neg (not_le.mp hc)] at h ⊢
        rw [neg_one_mul, abs_of_nonpos (by linarith : c - -a ≤ 0)]
        exact ⟨by norm_num, by ring, by ring⟩
    next h =>
      have hp : 0 < a := (abs_nonneg c).trans_lt (not_le.mp h)
      rw [abs_div, abs_of_pos hp, div_mul_cancel₀ _ hp.ne', sub_self, abs_zero]
      refine ⟨(div_le_one hp).mpr (not_le.mp h).le,?_,?_⟩ <;> field_simp <;> ring
  have he : cost A b c ((-k) • y) = t := (cost_ray hy c k).trans hk.2.1
  refine ⟨ha,he,⟨_,he⟩,?_⟩
  rintro _ ⟨x,rfl⟩
  exact hk.2.2.ge.trans (supporting hA hy c k hk.1 x)

/-- Equations (57)–(60). The two scalar identities supplied by
Lemma III.1 connect the actual minimum in (51)–(52) to the three bounds. -/
public theorem holevo_minimum (A : M) (hA : A.PosDef) (b : V) (c cs cr cz : ℝ)
    (hz : cz = cs + 2*|c|) (hr : cz-cr = b ⬝ᵥ (A⁻¹ *ᵥ b)) :
    IsLeast (Set.range fun x : V => cs + cost A b c x) (CH cs cr cz) := by
  have hm := quadratic_minimum A hA b c
  let a := b ⬝ᵥ (A⁻¹ *ᵥ b)
  let t := if a ≤ |c| then 2*|c|-a else c^2/a
  have hf : CH cs cr cz = cs + t := by
    change cz-cr = a at hr
    unfold t
    split
    next h => rw [CH_eq_CR (by linarith : cr ≥ (cz+cs)/2)];linarith
    next h =>
      have ha : 0 < a := (abs_nonneg c).trans_lt (not_le.mp h)
      rw [CH_eq_CS_add (by linarith) (by linarith), hr, hz]
      field_simp
      ring_nf
      rw [sq_abs]
  rw [hf]
  obtain ⟨x,hx⟩ := hm.2.2.1
  refine ⟨⟨x,congrArg (cs + ·) hx⟩,?_⟩
  rintro _ ⟨y,rfl⟩
  exact add_le_add le_rfl (hm.2.2.2 (Set.mem_range_self y))

end QatlibQuantumMeasurement.Papers.HolevoQubit15
