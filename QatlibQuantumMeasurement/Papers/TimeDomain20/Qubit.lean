module

public import QatlibQuantumMeasurement.Papers.TimeDomain20.Times
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Analysis.Complex.Order
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! ## Qubit effects in Theorems 2 and 3

The overlap vectors use the actual entries of (18) and (24), in
identity, X, Y, Z order for the four-outcome experiment.
-/

@[expose] public section
open Complex Matrix
open scoped ComplexOrder
namespace QatlibQuantumMeasurement.Papers.TimeDomain20
noncomputable section
local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

def flip (A : Q) : Q := !![A 0 0, -A 0 1; -A 1 0, A 1 1]

def swaps (A : Q) : Q := !![A 1 1,A 1 0;A 0 1,A 0 0]

def orbit (A : Q) : Fin 4 → Q := ![A,swaps A,flip (swaps A),flip A]

def M₁ : Q := !![1/5,1/6;1/6,1/3]
def M₂ : Q := !![3/10,1/7+I/10;1/7-I/10,1/6]
def M₀ : Q := !![1/5,1/6+I/10;1/6-I/10,3/10]

private def gram (p q : ℝ) (z : ℂ) : Q :=
  p • vecMulVec ![1,z] (star ![1,z]) +
    q • vecMulVec ![0,1] (star ![0,1])

private theorem gram_pos (p q : ℝ) (z : ℂ) (hp : 0 ≤ p) (hq : 0 ≤ q) :
    (gram p q z).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).smul hp).add
    ((posSemidef_vecMulVec_self_star _).smul hq)

/-- The three initial settings in (15) and (22) are positive. -/
theorem positive_seeds : M₁.PosSemidef ∧ M₂.PosSemidef ∧ M₀.PosSemidef := by
  have h₁ : M₁ = gram (1/5) (7/36) (5/6) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M₁,gram,vecMulVec,Complex.real_smul,map_ofNat]
  have h₂ : M₂ = gram (3/10) (16/245) (10/21-I/3) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M₂,gram,vecMulVec,Complex.real_smul,map_ofNat] <;> ring_nf
    norm_num
  have h₀ : M₀ = gram (1/5) (1/9) (5/6-I/2) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [M₀,gram,vecMulVec,Complex.real_smul,map_ofNat] <;> ring_nf
    norm_num
  rw [h₀,h₁,h₂]
  exact ⟨gram_pos _ _ _ (by norm_num) (by norm_num),gram_pos _ _ _ (by norm_num) (by norm_num),
    gram_pos _ _ _ (by norm_num) (by norm_num)⟩

/-- The virtual effects are unitary conjugates and sum to the identity. -/
theorem virtual_qubit (A : Q) (h : A.PosSemidef) :
    (flip A).PosSemidef ∧ (swaps A).PosSemidef ∧ (flip (swaps A)).PosSemidef ∧
    (∑ i, orbit A i) = (2*A.trace) • (1:Q) := by
  have hf (B : Q) (hb : B.PosSemidef) : (flip B).PosSemidef := by
    let Z : Q := !![1,0;0,-1]
    have e : flip B = Zᴴ * B * Z := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Z,flip,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e]
    exact hb.conjTranspose_mul_mul_same _
  have hs : (swaps A).PosSemidef := by
    let X : Q := !![0,1;1,0]
    have e : swaps A = Xᴴ * A * X := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [X,swaps,Matrix.mul_apply,Fin.sum_univ_two]
    rw [e]
    exact h.conjTranspose_mul_mul_same _
  refine ⟨hf A h,hs,hf _ hs,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [orbit, Fin.sum_univ_succ, flip, swaps, Matrix.trace] <;> ring

def dephasing (A X : Q) : Fin 2 → ℂ := ![(A*X).trace,(flip A*X).trace]

/-- Both dephasing settings resolve the state at two arbitrary distinct times. -/
theorem dephasing_complete (γ : ℝ) (hp : 0 < γ) {t : Fin 2 → ℝ} (ht : Function.Injective t)
    {X Y : Q}
    (h₁ : ∀ j, sample ![γ] (dephasing M₁ X) (t j) = sample ![γ] (dephasing M₁ Y) (t j))
    (h₂ : ∀ j, sample ![γ] (dephasing M₂ X) (t j) = sample ![γ] (dephasing M₂ Y) (t j)) :
    M₁ + flip M₁ + M₂ + flip M₂ = 1 ∧ X = Y := by
  have hh : ∀ i, (![γ] : Fin 1 → ℝ) i > 0 := by intro i;fin_cases i;exact hp
  have he := time_inverse (Function.injective_of_subsingleton _) hh ht h₁
  have hf := time_inverse (Function.injective_of_subsingleton _) hh ht h₂
  have a := congrFun he 0
  have b := congrFun he 1
  have c := congrFun hf 0
  have d := congrFun hf 1
  simp [M₁,M₂,dephasing,flip,Matrix.trace,vecMul,dotProduct,Fin.sum_univ_two] at a b c d
  constructor
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M₁,M₂,flip]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · linear_combination -(5/4)*(a+b)+(5/2)*(c+d)
  · apply mul_left_cancel₀ I_ne_zero
    linear_combination (3*I/2+15/7)*(a-b)-(5/2)*(c-d)
  · apply mul_left_cancel₀ I_ne_zero
    linear_combination (3*I/2-15/7)*(a-b)+(5/2)*(c-d)
  · linear_combination (9/4)*(a+b)-(3/2)*(c+d)

def pauliRead (A X : Q) (i : Fin 4) : ℂ := (orbit A i * X).trace

/-- Four samples suffice whenever all three Pauli components of the
chosen effect are nonzero. -/
theorem pauli_complete (A : Q) (h₀ : A 0 0 + A 1 1 ≠ 0) (hz : A 0 0 - A 1 1 ≠ 0)
    (hx : A 0 1 + A 1 0 ≠ 0) (hy : A 0 1 - A 1 0 ≠ 0)
    {g : Fin 3 → ℝ} (hg : Function.Injective g) (hp : ∀ i, 0 < g i)
    {t : Fin 4 → ℝ} (ht : Function.Injective t) {X Y : Q}
    (h : ∀ j, sample g (pauliRead A X) (t j) = sample g (pauliRead A Y) (t j)) : X = Y := by
  have he := time_inverse hg hp ht h
  have a := congrFun he 0
  have b := congrFun he 1
  have c := congrFun he 2
  have d := congrFun he 3
  simp [pauliRead,orbit,flip,swaps,Matrix.trace,Matrix.mul_apply,vecMul,dotProduct,Fin.sum_univ_two] at a b c d
  have p : X 0 0 + X 1 1 = Y 0 0 + Y 1 1 := by
    apply mul_left_cancel₀ h₀
    linear_combination (a+b+c+d)/2
  have q : X 0 0 - X 1 1 = Y 0 0 - Y 1 1 := by
    apply mul_left_cancel₀ hz
    linear_combination (a-b-c+d)/2
  have r : X 0 1 + X 1 0 = Y 0 1 + Y 1 0 := by
    apply mul_left_cancel₀ hx
    linear_combination (a+b-c-d)/2
  have s : X 1 0 - X 0 1 = Y 1 0 - Y 0 1 := by
    apply mul_left_cancel₀ hy
    linear_combination (a-b+c-d)/2
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one]
  · linear_combination (p+q)/2
  · linear_combination (r-s)/2
  · linear_combination (r+s)/2
  · linear_combination (p-q)/2

def viable (A : Q) : Prop :=
  A 0 0 + A 1 1 ≠ 0 ∧ A 0 0 - A 1 1 ≠ 0 ∧ A 0 1 + A 1 0 ≠ 0 ∧ A 0 1 - A 1 0 ≠ 0

/-- The two nonreal projectors of (26), with the SIC weight 1/2. -/
def tilted (b : Bool) : Q :=
  let x := -(Real.sqrt 2 : ℂ) / 12
  let y := (if b then (1:ℂ) else -1) * (Real.sqrt 6 : ℂ) / 12
  !![1/6,x+y*I;x-y*I,1/3]

/-- Theorem 3 and the two successful substitutions of (27). -/
theorem four_time_seeds : (M₀.trace = 1/2 ∧ viable M₀) ∧
    ∀ b, (tilted b).trace = 1/2 ∧ viable (tilted b) := by
  have aux (x y : ℂ) (hx : x ≠ 0) (hy : y ≠ 0) :
      (x+y*I)+(x-y*I) ≠ 0 ∧ (x+y*I)-(x-y*I) ≠ 0 := by
    rw [show (x+y*I)+(x-y*I) = 2*x by ring,show (x+y*I)-(x-y*I) = 2*y*I by ring]
    exact ⟨mul_ne_zero two_ne_zero hx,mul_ne_zero (mul_ne_zero two_ne_zero hy) I_ne_zero⟩
  constructor
  · have h := aux (1/6) (1/10) (by norm_num) (by norm_num)
    rw [show 1/10*I = I/10 by ring] at h
    refine ⟨?_,?_,?_,h⟩ <;> norm_num [M₀,Matrix.trace,Fin.sum_univ_two]
  intro b
  unfold tilted
  dsimp only
  refine ⟨?_,?_,?_,aux _ _ ?_ ?_⟩
  · norm_num [Matrix.trace, Fin.sum_univ_two]
  · norm_num
  · norm_num
  · simp
  · cases b <;> simp

/-- The real seeds Π₁ and Π₂ both miss the imaginary coherence. -/
theorem real_seeds_blind (a b c : ℂ) :
    let A : Q := !![a,b;b,c]
    let X : Q := !![1/2,I/2;-I/2,1/2]
    let Y : Q := !![1/2,-I/2;I/2,1/2]
    X ≠ Y ∧ pauliRead A X = pauliRead A Y := by
  intro A X Y
  constructor
  · intro he
    have h : I/2 = -I/2 := congrArg (fun Z : Q => Z 0 1) he
    exact I_ne_zero (by linear_combination h)
  funext j
  fin_cases j <;> simp [pauliRead,orbit,A,X,Y,swaps,flip,Matrix.trace,Fin.sum_univ_two] <;> ring

end
end QatlibQuantumMeasurement.Papers.TimeDomain20
