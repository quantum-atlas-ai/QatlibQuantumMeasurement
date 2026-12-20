module

public import QatlibQuantumMeasurement.Papers.AdaptiveDim20.PairFisher
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Analysis.Matrix.Order
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
public import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-! ## Basis counts and the local information comparison in (10)–(19) -/

@[expose] public section
open Filter Matrix
open scoped ComplexOrder
namespace QatlibQuantumMeasurement.Papers.AdaptiveDim20
noncomputable section

/-- Every unordered pair belongs to a unique round on the odd cycle.
In each round the matching is an involution with one fixed vertex. -/
theorem odd_matchings (D : ℕ) :
    let R := ZMod (2*D+1)
    (∀ i j : R, ∃! c : R, 2*c-i=j) ∧
    (∀ c i : R, 2*c-(2*c-i)=i ∧ (2*c-i=i ↔ i=c)) := by
  dsimp
  have ht : (2:ZMod (2*D+1)) * (D+1) = 1 := by
    have h := ZMod.natCast_self (2*D+1)
    push_cast at h
    linear_combination h
  have hu : Function.Injective (fun x : ZMod (2*D+1) => 2*x) := by
    intro i j h
    change 2*i=2*j at h
    calc
      i = (2*(D+1))*i := by rw [ht,one_mul]
      _ = (2*(D+1))*j := by linear_combination (D+1:ZMod (2*D+1))*h
      _ = j := by rw [ht,one_mul]
  constructor
  · intro i j
    refine ⟨(D+1)*(i+j), by dsimp only; rw [← mul_assoc,ht,one_mul,add_sub_cancel_left], fun c h => hu ?_⟩
    change 2*c=2*((D+1)*(i+j))
    rw [← mul_assoc,ht,one_mul]
    exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)
  intro c i
  refine ⟨by ring, ?_⟩
  rw [sub_eq_iff_eq_add,← two_mul]
  exact ⟨fun h => (hu h).symm, fun h => by rw [h]⟩

/-- The extra endpoint allowed in (11) creates a pair with the same two
indices. Here d=4, D=1, k=0 and μ=1. Its real minus row vanishes. -/
theorem even_endpoint :
    let i : Fin 4 := ⟨(1+0-1)%3, by decide⟩
    let j : Fin 4 := ⟨(1+0+1+1)%3, by decide⟩
    i = j ∧ pairKet i j (-1) = 0 := by
  intro i j
  refine ⟨rfl,?_⟩
  change pairKet i i (-1) = 0
  funext z
  by_cases h : z=i <;> simp [pairKet,h]

/-- The capacity lower bounds. Count d singleton rays and 2d(d−1)
pair rays. At odd d, at most d−1 rows of a basis can be paired. -/
theorem basis_budget (d m : ℕ) (hd : 2 ≤ d)
    (rows : d + 2*d*(d-1) ≤ m*d)
    (pairs : d%2 = 1 → 2*d*(d-1) ≤ m*(d-1)) :
    2*d-1+d%2 ≤ m := by
  have hi := Nat.mod_lt d (by decide : 0<2)
  by_cases h : d%2=1
  · have h1 := Nat.le_of_mul_le_mul_right (pairs h) (by omega)
    omega
  have h2 : (2*d-1)*d ≤ m*d := by
    rw [Nat.sub_mul]
    have hs : d-1+1=d := by omega
    have h3 : 2*d*(d-1)+2*d = 2*d*d := by rw [← Nat.mul_succ,Nat.succ_eq_add_one,hs]
    omega
  have := Nat.le_of_mul_le_mul_right h2 (by omega)
  omega

/-- Combined Fisher information of the two outcomes in a pair.
The diagonal change a and the coherence change b do not mix. -/
theorem pair_split (a b s : ℝ) (hs : 0 < s) :
    ((a+b)/2)^2/(s/2) + ((a-b)/2)^2/(s/2) = a^2/s + b^2/s := by
  field_simp
  ring

/-- At I/3, use diagonal perturbation (1/2,−1/2,0). For each of
the centers 0 and 1, both pair outcomes have derivative of magnitude 1/4.
Both phases give the same information. Center 2 contributes zero. -/
theorem diagonal_counterexample :
    let J : ℝ := 2 * ((1/2)^2/(1/3))
    let FI : ℝ := 4 * ((1/2)^2/(1/3) + 2*((1/4)^2/(1/3))) / 6
    FI = 3/4 ∧ J = 3/2 ∧ FI ≠ (1+1)*J/6 := by norm_num

/-- The omission in (15) does not invalidate the lower bound in
(17). The pair-sum information contributes a nonnegative term. -/
theorem information_bound {d : ℕ} (hd : 2 ≤ d) (D A R : ℝ) (hD : 0 ≤ D) (hr : 0 ≤ R) :
    let M : ℝ := 2*d - 1 + (d%2:ℕ)
    (D+A)/M ≤ ((1+(d%2:ℕ))*D+A+R)/M := by
  intro M
  have hh : (2:ℝ) ≤ d := by exact_mod_cast hd
  have hp : (0:ℝ) ≤ ↑(d%2) := by positivity
  apply div_le_div_of_nonneg_right _ (show 0 ≤ M by unfold M; linarith)
  nlinarith

/-- The dimension comparison following (19). -/
theorem factor_limit : basisFactor 2 = 1 ∧ Tendsto basisFactor atTop (nhds 2) := by
  refine ⟨by norm_num [basisFactor],?_⟩
  have hh : Tendsto (fun n : ℕ => 3 / ((n:ℝ)+1)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right atTop (1:ℝ) tendsto_natCast_atTop_atTop)
  have he : Tendsto (fun n : ℕ => 2 - basisFactor n) atTop (nhds 0) := by
    refine squeeze_zero (fun n => sub_nonneg.mpr (basis_factor_lt_two n).le) (fun n => ?_) hh
    have hp : (0:ℝ) ≤ ↑(n%2) := by positivity
    unfold basisFactor
    field_simp
    linarith
  simpa using (tendsto_const_nhds (x := (2:ℝ))).sub he

/-- Equations (17)–(19), conditional on the stated information bound,
efficient covariance and local quadratic risk formula. Taking a trace
avoids ordering products of noncommuting Hermitian matrices. -/
theorem efficient_risk {d : ℕ} (hd : 2 ≤ d)
    (J I C : Matrix (Fin (d^2-1)) (Fin (d^2-1)) ℂ) (N : ℝ) (hn : 0 < N)
    (hc : C.PosSemidef) (hi : I*C = 1)
    (h : (((2*(d:ℝ) - 1 + (d%2:ℕ) : ℝ):ℂ) • I - J).PosSemidef) :
    (J*C).trace.re / (4*N) ≤ basisFactor d * ((d-1:ℝ)*(d+1)^2/(4*N)) := by
  have he := (FirstOrder10.trace_mul_posSemidef_re_nonneg h hc).1
  rw [Matrix.sub_mul,Matrix.smul_mul,hi,trace_sub,trace_smul,trace_one,Fintype.card_fin,
    smul_eq_mul,Complex.sub_re,Complex.re_ofReal_mul,Complex.natCast_re] at he
  rw [Nat.cast_sub (by nlinarith : 1 ≤ d^2),Nat.cast_pow,Nat.cast_one] at he
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (sub_nonneg.mp he).trans_eq ?_
  unfold basisFactor
  field_simp
  ring

end
end QatlibQuantumMeasurement.Papers.AdaptiveDim20
