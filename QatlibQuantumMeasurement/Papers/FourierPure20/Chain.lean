module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.MinimalPureBases
public import Mathlib.Data.Fintype.Sum
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FieldSimp

/-! ## Fourier blocks of (3) and (7)

The first two rows are sufficient along the path of consecutive
coordinates. In the second C preparation the amplitude of row 1
changes sign. This has no effect on the recorded probability.
-/

@[expose] public section
open Complex
open QatlibQuantumMeasurement.Papers.MinimalONB23
namespace QatlibQuantumMeasurement.Papers.FourierPure20

noncomputable section

/-- The conjugate of the third root used in the kets of (7). -/
def slope : ℂ := (-1 - (Real.sqrt 3 : ℂ)*I)/2

def fourRows (odd : Bool) (a b : ℂ) : Fin 4 → ℝ :=
  let s : ℂ := if odd then -1 else 1
  ![normSq (a+b)/4, normSq (s*(a-I*b))/4, normSq (a-b)/4, normSq (s*(a+I*b))/4]

def threeRows (a b : ℂ) : Fin 4 → ℝ :=
  ![normSq (a+b)/3, normSq (a+slope*b)/3, normSq (a+star slope*b)/3, 0]

private theorem recovered {a b c d z : ℂ}
    (ha : normSq a = normSq c) (hb : normSq b = normSq d)
    (hz : z.im ≠ 0)
    (h₀ : normSq (a+b) = normSq (c+d))
    (h₁ : normSq (a+z*b) = normSq (c+z*d)) : star a*b = star c*d := by
  have h (t : ℂ) (ht : normSq (a+t*b) = normSq (c+t*d)) :
      (star a*b*t).re = (star c*d*t).re := by
    have he (u v : ℂ) : normSq (u+t*v) =
        normSq u + normSq t * normSq v + 2*(star u*v*t).re := by
      have k := normSq_add_phase_mul u (t*v) 1 (by simp)
      rw [one_mul, one_mul, normSq_mul, show star u*(t*v) = star u*v*t by ring] at k
      exact k
    rw [he,he,ha,hb] at ht
    linarith
  exact phase_unique_of_im_ne_zero (Γ₁ := 1) (Γ₂ := z) (by simpa using hz)
    (h 1 (by simpa using h₀)) (h z h₁)

private theorem propagate {n : ℕ} {x y : Fin (n+1) → ℂ}
    (hx : ∀ i, x i ≠ 0) (hz : ∀ i, normSq (x i) = normSq (y i))
    (hp : ∀ i : Fin n, star (x i.castSucc) * x i.succ = star (y i.castSucc) * y i.succ) :
    ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a*x i := by
  let a := y 0 / x 0
  have ha : normSq a = 1 := by
    rw [show a = _ from rfl, normSq_div, ← hz, div_self (normSq_pos.mpr (hx _)).ne']
  have hstar : a*star a = 1 := by rw [star_def,mul_conj,ha,ofReal_one]
  refine ⟨a,ha,Fin.induction (div_mul_cancel₀ (y 0) (hx 0)).symm ?_⟩
  intro i ih
  apply mul_left_cancel₀ (star_ne_zero.mpr (hx i.castSucc))
  have he := hp i
  rw [ih, star_mul] at he
  calc
    _ = (a * star a) * (star (x i.castSucc) * y i.succ) := by rw [hstar, one_mul]
    _ = a * (star (x i.castSucc) * star a * y i.succ) := by ring
    _ = _ := by rw [← he]; ring

/-- Protocol 1, using both ancilla preparations of C1. -/
theorem recover_C {n : ℕ} {x y : Fin (n+1) → ℂ}
    (hx : ∀ i, x i ≠ 0) (hz : ∀ i, normSq (x i) = normSq (y i))
    (h : ∀ i : Fin n, fourRows (i.val % 2 == 1) (x i.castSucc) (x i.succ) =
      fourRows (i.val % 2 == 1) (y i.castSucc) (y i.succ)) :
    ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a*x i := by
  refine propagate hx hz fun i => recovered (hz _) (hz _) (z := -I) (by simp) ?_ ?_
  · exact (div_left_inj' (by norm_num : (4:ℝ) ≠ 0)).mp (congrFun (h i) 0)
  · have e := congrFun (h i) 1
    have eq (p : Bool) (a b : ℂ) : fourRows p a b 1 = normSq (a + -I*b) / 4 := by
      change normSq ((if p then -1 else (1:ℂ)) * (a-I*b)) / 4 = _
      rw [normSq_mul,neg_mul,← sub_eq_add_neg]
      cases p <;> simp
    rw [eq,eq] at e
    exact (div_left_inj' (by norm_num : (4:ℝ) ≠ 0)).mp e

/-- Protocol 2, using D1 and D2 on the two alternating matchings. -/
theorem recover_D {n : ℕ} {x y : Fin (n+1) → ℂ}
    (hx : ∀ i, x i ≠ 0) (hz : ∀ i, normSq (x i) = normSq (y i))
    (h : ∀ i : Fin n, threeRows (x i.castSucc) (x i.succ) =
      threeRows (y i.castSucc) (y i.succ)) :
    ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a*x i := by
  refine propagate hx hz fun i => recovered (hz _) (hz _) (z := slope) ?_ ?_ ?_
  · have hn : Real.sqrt 3 ≠ 0 := by positivity
    simp [slope,div_ofNat_im,hn]
  · exact (div_left_inj' (by norm_num : (3:ℝ) ≠ 0)).mp (congrFun (h i) 0)
  · exact (div_left_inj' (by norm_num : (3:ℝ) ≠ 0)).mp (congrFun (h i) 1)

/-- Count labels by preparation, block, and row. The untouched row
in a D block has no probability on the ancilla-zero subspace. -/
theorem active_labels (m : ℕ) :
    (∀ a b, threeRows a b 3 = 0) ∧
    Fintype.card (Fin (2*m) ⊕ (Fin 2 × Fin m × Fin 4)) = 5*(2*m) ∧
    Fintype.card (Fin (2*m) ⊕ (Fin 2 × Fin m × Fin 3)) = 4*(2*m) := by
  refine ⟨fun _ _ => rfl,?_⟩
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  omega

end
end QatlibQuantumMeasurement.Papers.FourierPure20
