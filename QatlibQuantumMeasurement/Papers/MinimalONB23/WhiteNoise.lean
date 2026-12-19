module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.MinimalPureBases
import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# The white-noise inversion in Appendix D

We use two quadratures (phases zero and π/2). The coefficient
|a||b| cancels under (33), as required in the linear system (35).
The smaller root is the one with nonnegative corrected populations.
-/

namespace QatlibQuantumMeasurement.Papers.MinimalONB23.WhiteNoise

noncomputable section

def population (d t u : ℝ) := (1-t)*u^2 + t/d

def reading (d t u v a b c : ℝ) :=
  (1-t)*(a^2*u^2 + b^2*v^2 + 2*a*b*u*v*c) + t/d*(a^2+b^2)

def shift (p q a b r : ℝ) := (r - p*a^2 - q*b^2) / (a*b)

def recover (d p q x y : ℝ) := d/2 * (p + q - Real.sqrt ((p-q)^2 + (x^2+y^2)))

private theorem cancellation (d t u v a b c : ℝ) (h : a*b ≠ 0) :
    shift (population d t u) (population d t v) a b (reading d t u v a b c) =
      2*(1-t)*u*v*c := by
  unfold shift population reading
  rw [div_eq_iff h]
  ring

/-- Normalized balanced projectors and a pure input of equal real
amplitudes. The extra factor in (34) halves the observed shift. -/
theorem printed_shift :
    let a := Real.sqrt 2 / 2
    let p := population 2 (1/4) a
    a^2+a^2 = 1 ∧ shift p p a a (reading 2 (1/4) a a a a 1) = 3/4 ∧
      2*(1-(1:ℝ)/4)*a*a*a*a*1 = 3/8 := by
  intro a p
  have ha : a*a = 1/2 := by
    unfold a
    rw [div_mul_div_comm,Real.mul_self_sqrt (by norm_num)]
    norm_num
  have hn : a*a ≠ 0 := by norm_num [ha]
  refine ⟨by rw [sq,ha];norm_num,?_,?_⟩
  · unfold p
    rw [cancellation _ _ _ _ _ _ _ hn]
    linear_combination 3/2*ha
  · linear_combination (3/2*a^2+3/4)*ha

/-- Equations (32)–(33) and (35)–(39), from probabilities to the
mixture weight and the original pair of populations. -/
theorem recover_pair (d t u v a b c s : ℝ) (hd : 0 < d) (ht : t < 1)
    (hab : a*b ≠ 0) (hcs : c^2 + s^2 = 1) :
    let p := population d t u
    let q := population d t v
    let x := shift p q a b (reading d t u v a b c)
    let y := shift p q a b (reading d t u v a b s)
    let w := recover d p q x y
    x^2+y^2 = 4*(1-t)^2*u^2*v^2 ∧ w = t ∧
    (p-w/d)/(1-w) = u^2 ∧ (q-w/d)/(1-w) = v^2 := by
  intro p q x y w
  have hl : x^2+y^2 = 4*(1-t)^2*u^2*v^2 := by
    unfold x y p q
    rw [cancellation _ _ _ _ _ _ _ hab, cancellation _ _ _ _ _ _ _ hab]
    linear_combination 4*(1-t)^2*u^2*v^2*hcs
  have hr : (p-q)^2 + (x^2+y^2) = ((1-t)*(u^2+v^2))^2 := by
    rw [hl]
    unfold p q population
    ring
  have hw : w = t := by
    unfold w recover
    rw [hr, Real.sqrt_sq (mul_nonneg (sub_nonneg.mpr ht.le)
      (add_nonneg (sq_nonneg _) (sq_nonneg _)))]
    unfold p q population
    field_simp
    ring
  refine ⟨hl,hw,?_,?_⟩ <;> rw [hw, div_eq_iff (sub_pos.mpr ht).ne'] <;>
    simp only [p,q,population] <;> ring

end
end QatlibQuantumMeasurement.Papers.MinimalONB23.WhiteNoise
