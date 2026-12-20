module

public import QatlibQuantumMeasurement.Papers.TimeDomain20.Times
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! ## Theorem 4, arbitrary starting qutrit SIC effect

Use cyclic indices. The root table w is the additive character
r ↦ exp(2πir/3). The argument only needs its defining identities.
-/

@[expose] public section
open Matrix Complex
namespace QatlibQuantumMeasurement.Papers.TimeDomain20

noncomputable section
local notation "Z" => ZMod 3
local notation "Q" => Matrix Z Z ℂ

structure Roots where
  w : Z → ℂ
  zero : w 0 = 1
  add : ∀ a b, w (a+b) = w a * w b
  neg : ∀ a, star (w a) = w (-a)
  sep : w 1 ≠ w (-1)
  sum : w 1 + w (-1) = -1

/-- The supplied root exp(2πi/3) and its powers. -/
def thirdRoots : Roots where
  w := ZMod.stdAddChar
  zero := AddChar.map_zero_eq_one _
  add := AddChar.map_add_eq_mul _
  neg := by
    intro a
    rw [ZMod.stdAddChar_apply,ZMod.stdAddChar_apply,AddChar.map_neg_eq_inv]
    exact (Circle.coe_inv_eq_conj _).symm
  sep := fun h => (show (1:Z) ≠ -1 by decide) (ZMod.injective_stdAddChar h)
  sum := by
    let w : AddChar Z ℂ := ZMod.stdAddChar
    have hne : w 1 - 1 ≠ 0 := by
      rw [sub_ne_zero,← w.map_zero_eq_one]
      exact (show Function.Injective w from ZMod.injective_stdAddChar).ne (by decide)
    have a : w 1 * w 1 = w (-1) := by
      rw [← w.map_add_eq_mul,show (1:Z)+1 = -1 by decide]
    have b : w 1 * w (-1) = 1 := by rw [← w.map_add_eq_mul,add_neg_cancel,w.map_zero_eq_one]
    change w 1 + w (-1) = -1
    apply mul_left_cancel₀ hne
    linear_combination a+b

/-- The Weyl matrix in (30). -/
def W (r : Roots) (k l : Z) : Q :=
  of fun a b => if b = a+l then r.w (k*a) else 0

/-- The overlapped entries of (31), with support j and j+1. -/
def qprob (r : Roots) (X : Q) (i j : Z) : ℂ :=
  (X j j + X (j+1) (j+1) + r.w (-i)*X j (j+1) + r.w i*X (j+1) j)/6

private theorem entry (r : Roots) (X : Q) (k l a b : Z) :
    (W r k l * X * (W r k l)ᴴ) a b = r.w (k*(a-b))*X (a+l) (b+l) := by
  rw [Matrix.mul_apply,Finset.sum_eq_single (b+l)]
  · rw [Matrix.mul_apply,Finset.sum_eq_single (a+l)]
    · rw [show k*(a-b) = k*a + -(k*b) by ring,r.add]
      simp [W,r.neg]
      ring
    · intro i _ h
      simp [W,h]
    · simp
  · intro i _ h
    simp [W,h]
  · simp

/-- The pairing form of (33), for every input matrix. -/
theorem weyl_translate (r : Roots) (X : Q) (i j k l : Z) :
    qprob r (W r k l * X * (W r k l)ᴴ) i j = qprob r X (i+k) (j+l) := by
  simp only [qprob, entry, sub_self, mul_zero, r.zero, one_mul,
    show j+1-j = 1 by abel, show j-(j+1) = -1 by abel, mul_one, mul_neg,
    show j+1+l = j+l+1 by abel, neg_add, r.add]
  ring

private theorem separate (r : Roots) {X Y : Q} (h : ∀ i j, qprob r X i j = qprob r Y i j) :
    X = Y := by
  have pair (j : Z) :
      X j (j+1) = Y j (j+1) ∧ X (j+1) j = Y (j+1) j ∧
      X j j + X (j+1) (j+1) = Y j j + Y (j+1) (j+1) := by
    have a := h 0 j
    have b := h 1 j
    have c := h (-1) j
    simp only [qprob, neg_zero, neg_neg,r.zero,one_mul] at a b c
    have hs : X j (j+1) + X (j+1) j = Y j (j+1) + Y (j+1) j := by
      apply mul_left_cancel₀ (show 2-(r.w 1 + r.w (-1)) ≠ 0 by rw [r.sum]; norm_num)
      linear_combination 6*(2*a-b-c)
    have hd : X (j+1) j - X j (j+1) = Y (j+1) j - Y j (j+1) := by
      apply mul_left_cancel₀ (sub_ne_zero.mpr r.sep)
      linear_combination 6*(b-c)
    refine ⟨?_,?_,?_⟩
    · linear_combination (hs-hd)/2
    · linear_combination (hs+hd)/2
    · linear_combination 6*a-hs
  have cyc (j : Z) : j+1+1+1 = j := by
    rw [add_assoc,add_assoc,show (1:Z)+(1+1) = 0 by decide,add_zero]
  ext i j
  have cases : ∀ i j : Z, i=j ∨ i=j+1 ∨ j=i+1 := by decide
  rcases cases i j with rfl|rfl|rfl
  · have a := (pair i).2.2
    have b := (pair (i+1)).2.2
    have c := (pair (i+1+1)).2.2
    rw [cyc] at c
    linear_combination (a-b+c)/2
  · exact (pair j).2.1
  · exact (pair i).1

/-- One effect and nine distinct samples give the whole input. The
enumeration can order the eight nonidentity Weyl modes arbitrarily. -/
theorem nine_times (r : Roots) (i j : Z) (e : Fin 9 ≃ (Z × Z)) (he : e 0 = (0,0))
    {g : Fin 8 → ℝ} (hg : Function.Injective g) (hp : ∀ k, 0 < g k)
    {t : Fin 9 → ℝ} (ht : Function.Injective t) {X Y : Q}
    (h : ∀ k, sample g (fun a => qprob r
      (W r (e a).1 (e a).2 * X * (W r (e a).1 (e a).2)ᴴ) i j) (t k) =
      sample g (fun a => qprob r
      (W r (e a).1 (e a).2 * Y * (W r (e a).1 (e a).2)ᴴ) i j) (t k)) :
    qprob r X i j = qprob r Y i j ∧ X = Y := by
  have hv := time_inverse hg hp ht h
  simp_rw [weyl_translate] at hv
  refine ⟨by simpa [he] using congrFun hv 0, separate r ?_⟩
  intro a b
  simpa using congrFun hv (e.symm (a-i,b-j))

end
end QatlibQuantumMeasurement.Papers.TimeDomain20
