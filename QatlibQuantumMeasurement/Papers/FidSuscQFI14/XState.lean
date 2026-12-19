module

public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# X-state blocks and the phase information in Eqs. (23)–(30), (42)–(44)

In the order 00,11,01,10 the state is a direct sum of two blocks.
The first Z generator has signs (+,−) on both. The second has the
opposite signs on the odd block. The SLD computation admits singular
blocks, including the Bell endpoint.
-/

open Matrix Complex
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.FidSuscQFI14.XState
noncomputable section

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def block (a d : ℝ) (w : ℂ) : M := !![a,star w;w,d]

def Z : M := !![1,0;0,-1]

def tangent (A : M) := (-I) • (Z*A - A*Z)

def sld (a d : ℝ) (w : ℂ) := (2/((a+d:ℝ):ℂ)) • tangent (block a d w)

def info (A L K : M) := (A * (L*K+K*L)).trace.re/2

/-- A positive, trace-one X state with a=b=c=d=w=z=1/4 has
rank at most two, contrary to the rank assertion below (24). -/
theorem rank_drop :
    let ρ : Matrix (Fin 4) (Fin 4) ℂ :=
      !![1/4,0,0,1/4;0,1/4,1/4,0;0,1/4,1/4,0;1/4,0,0,1/4]
    ρ.PosSemidef ∧ ρ.trace = 1 ∧ ρ.rank < 3 ∧ Real.sqrt (1/4 * (1/4)) = 1/4 := by
  intro ρ
  let A : Matrix (Fin 4) (Fin 2) ℂ := !![1/2,0;0,1/2;0,1/2;1/2,0]
  have he : ρ = A * Aᴴ := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [ρ,A,mul_apply,Fin.sum_univ_two] <;> norm_num [map_ofNat]
  refine ⟨he.symm ▸ posSemidef_self_mul_conjTranspose A,?_,?_,?_⟩
  · norm_num [ρ,trace,Fin.sum_univ_succ]
  · rw [he]
    exact lt_of_le_of_lt (rank_mul_le_left _ _) ((rank_le_card_width A).trans_lt (by simp))
  · rw [← sq,Real.sqrt_sq (by norm_num)]

private theorem tang (a d : ℝ) (w : ℂ) :
    tangent (block a d w) = !![0,-2*I*star w;2*I*w,0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [tangent,block,Z] <;> ring

/-- The actual symmetric logarithmic derivative of a phase block. -/
theorem solves {a d : ℝ} {w : ℂ} (ha : 0 ≤ a) (_hd : 0 ≤ d) (hw : normSq w ≤ a*d) :
    (sld a d w).IsHermitian ∧
      (1/2:ℂ) • (block a d w*sld a d w + sld a d w*block a d w) =
      tangent (block a d w) := by
  constructor
  · unfold sld
    rw [tang]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [conjTranspose_apply]
  by_cases hz : a+d = 0
  · have hw' : w = 0 := normSq_eq_zero.mp (by nlinarith [normSq_nonneg w])
    simp [sld,tang,hz,hw']
    ext i j; fin_cases i <;> fin_cases j <;> rfl
  have hn : (a:ℂ)+d ≠ 0 := by exact_mod_cast hz
  simp only [sld,tang]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [block] <;> field_simp <;> ring

private lemma block_info (a d : ℝ) (w : ℂ) :
    info (block a d w) (sld a d w) (sld a d w) = 16*normSq w/(a+d) := by
  by_cases hz : a+d = 0
  · simp [info,sld,hz,tang]
  have hn : (a:ℂ)+d ≠ 0 := by exact_mod_cast hz
  have he : (block a d w * (sld a d w * sld a d w)).trace =
      ((16*normSq w/(a+d):ℝ):ℂ) := by
    simp only [sld,tang,trace,diag_apply,mul_apply,Fin.sum_univ_two]
    simp [block,← mul_conj]
    field_simp
    linear_combination -16*(a+d)*w*(starRingEnd ℂ w)*I_mul_I
  unfold info
  rw [mul_add,trace_add,he]
  simp only [add_re,ofReal_re]
  ring

/-- The diagonal and off-diagonal of (44), computed from the two
SLDs. Their common diagonal also gives (28). -/
theorem two_phases (a b c d : ℝ) (w : ℂ) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    let z := (Real.sqrt (b*c) : ℂ)
    let A := block a d w
    let B := block b c z
    let L := sld a d w
    let K := sld b c z
    info A L L + info B K K = 16*(normSq w/(a+d) + b*c/(b+c)) ∧
    info A L L + info B (-K) (-K) = 16*(normSq w/(a+d) + b*c/(b+c)) ∧
    info A L L + info B K (-K) = 16*(normSq w/(a+d) - b*c/(b+c)) := by
  intro z A B L K
  have hz : normSq z = b*c := by
    rw [show z = (Real.sqrt (b*c) : ℂ) from rfl,normSq_ofReal,
      Real.mul_self_sqrt (mul_nonneg hb hc)]
  have h1 : info B (-K) (-K) = info B K K := by simp [info]
  have h2 : info B K (-K) = -info B K K := by
    unfold info
    rw [mul_neg,neg_mul,← neg_add,mul_neg,trace_neg,neg_re,neg_div]
  rw [h1,h2]
  unfold A B L K
  rw [block_info,block_info,hz]
  constructor
  · ring
  constructor <;> ring

private lemma component {a d u : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d) (hu : 0 ≤ u)
    (h : u^2 ≤ a*d) : 16*u^2/(a+d) ≤ 8*u ∧ 2*u ≤ a+d := by
  have hl : 2*u ≤ a+d := by nlinarith [sq_nonneg (a-d)]
  refine ⟨?_,hl⟩
  by_cases hz : a+d = 0
  · rw [hz,div_zero];positivity
  rw [div_le_iff₀ ((add_nonneg ha hd).lt_of_ne (Ne.symm hz))]
  nlinarith

/-- Eq. (29) and the absolute bound. -/
theorem upper {a b c d : ℝ} (w : ℂ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : a+b+c+d = 1) (hw : normSq w ≤ a*d) :
    16*(normSq w/(a+d)+b*c/(b+c)) ≤ 8*(‖w‖+Real.sqrt (b*c)) ∧
      8*(‖w‖+Real.sqrt (b*c)) ≤ 4 := by
  rw [normSq_eq_norm_sq] at *
  have he := Real.sq_sqrt (mul_nonneg hb hc)
  obtain ⟨h₁,h₂⟩ := component ha hd (norm_nonneg w) hw
  obtain ⟨h₃,h₄⟩ := component hb hc (Real.sqrt_nonneg _) he.le
  rw [he] at h₃
  rw [mul_div_assoc] at h₁ h₃
  constructor <;> linarith

/-- The equality case a=d=|w|, b=c, including the Bell choice b=0. -/
theorem maximum {u b : ℝ} (_hu : 0 ≤ u) (hb : 0 ≤ b) (ht : u+b=1/2) :
    16*(u^2/(u+u)+b*b/(b+b)) = 4 ∧ 8*(u+Real.sqrt (b*b)) = 4 := by
  have h (x : ℝ) : x^2/(x+x) = x/2 := by
    by_cases hx : x = 0
    · simp [hx]
    rw [← two_mul]
    field_simp
  rw [h,← sq b,h,Real.sqrt_sq hb]
  constructor <;> linarith

end
end QatlibQuantumMeasurement.Papers.FidSuscQFI14.XState
