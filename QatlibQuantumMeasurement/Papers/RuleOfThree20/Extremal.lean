module

public import QatlibQuantumMeasurement.Papers.RuleOfThree20.LudersLikelihood
public import QatlibQuantumMeasurement.Papers.RuleOfThree20.Higher
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds

/-!
# The extremal probability hypothesis of Proposition 1

Testing the bounds on the spectral rays gives the operator bounds.
Equality at a density then forces the appropriate support identity.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qatlib.Concepts.AdaptiveCP.BranchTrace (Instrument)
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)
open QatlibQuantumMeasurement.Papers.SeqTomog20 (repeatBranch)

namespace QatlibQuantumMeasurement.Papers.RuleOfThree20
variable {N d : ℕ}

private theorem psd {X : Operator d} (hx : X.IsHermitian)
    (h : ∀ R, IsDensityOperator R → 0 ≤ (X*R).trace.re) : X.PosSemidef := by
  rw [hx.posSemidef_iff_eigenvalues_nonneg]
  intro i
  let v := (hx.eigenvectorBasis i).ofLp
  have hv : v ⬝ᵥ star v = 1 := by
    rw [show v = _ from rfl,← EuclideanSpace.inner_eq_star_dotProduct,
      inner_self_eq_norm_sq_to_K,hx.eigenvectorBasis.orthonormal.1 i]
    simp
  have hm := h (vecMulVec v (star v))
    ⟨posSemidef_vecMulVec_self_star _,by rw [trace_vecMulVec,hv]⟩
  rw [mul_vecMulVec,trace_vecMulVec,show X *ᵥ v = hx.eigenvalues i • v from
    hx.mulVec_eigenvectorBasis i,smul_dotProduct,hv] at hm
  simpa using hm

/-- Proposition 1, (7)–(9), allowing mixed density matrices. -/
public theorem extremal (hn : 1<N) (A R : Fin N → Operator d) (p q : ℝ)
    (ha : ∀ j, (A j).PosSemidef) (ht : ∑ j, A j = 1) (hr : ∀ i, IsDensityOperator (R i))
    (lo : ∀ j X, IsDensityOperator X → q ≤ (A j * X).trace.re)
    (hi : ∀ j X, IsDensityOperator X → (A j * X).trace.re ≤ p)
    (eq : ∀ j i, (A j * R i).trace.re = if j=i then p else q) :
    1/(N:ℝ) ≤ p ∧ q = (1-p)/((N:ℝ)-1) ∧
      ∀ j i, A j * R i = (((if j=i then p else q) : ℝ) : ℂ) • R i := by
  let u : Fin N := ⟨0,by omega⟩
  have hn' : 1<(N:ℝ) := by exact_mod_cast hn
  have hm : ∑ j, (A j * R u).trace.re = 1 := by
    rw [← Complex.re_sum,← trace_sum,← sum_mul,ht,one_mul,(hr u).2,Complex.one_re]
  have hN : 1 ≤ (N:ℝ)*p := by
    rw [← hm]
    exact (sum_le_sum (fun j _ => hi j (R u) (hr u))).trans_eq (by simp)
  have hq : p+((N:ℝ)-1)*q = 1 := by
    apply Eq.trans _ hm
    rw [← add_sum_erase _ _ (mem_univ u),eq,ite_eq_left rfl]
    congr 1
    rw [sum_congr (s₂:=univ.erase u) (g:=fun _ => q) rfl
      (fun j hj => (eq j u).trans (ite_eq_right (mem_erase.mp hj).1))]
    simp [Nat.cast_sub (show 1≤N by omega)]
  refine ⟨(div_le_iff₀ (by linarith : 0 < (N:ℝ))).mpr (by linarith),
    (eq_div_iff (by linarith : (N:ℝ)-1 ≠ 0)).mpr (by linarith),fun j i => ?_⟩
  by_cases he : j=i
  · have hu : ((p:ℂ) • (1:Operator d) - A j).PosSemidef := by
      apply psd (IsHermitian.sub (isHermitian_one.smul (by simp [IsSelfAdjoint]))
        (ha j).isHermitian)
      intro X hx
      simpa [sub_mul,Matrix.smul_mul,hx.2] using sub_nonneg.mpr (hi j X hx)
    have hz := FirstOrder10.posSemidef_mul_eq_zero_of_trace_re_eq_zero hu (hr i).1
      (by simp [sub_mul,(hr i).2,eq,he])
    rw [sub_mul,Matrix.smul_mul,one_mul] at hz
    rw [ite_eq_left he]
    exact (sub_eq_zero.mp hz).symm
  · have hl : (A j - (q:ℂ) • (1:Operator d)).PosSemidef := by
      apply psd ((ha j).isHermitian.sub (isHermitian_one.smul (by simp [IsSelfAdjoint])))
      intro X hx
      simpa [sub_mul,Matrix.smul_mul,hx.2] using sub_nonneg.mpr (lo j X hx)
    have hz := FirstOrder10.posSemidef_mul_eq_zero_of_trace_re_eq_zero hl (hr i).1
      (by simp [sub_mul,(hr i).2,eq,he])
    rw [sub_mul,Matrix.smul_mul,one_mul] at hz
    rw [ite_eq_right he]
    exact sub_eq_zero.mp hz

private theorem power_law (p q : ℝ) (i : Fin N) (n : ℕ) (w : Fin n → Fin N) :
    (∏ k, if w k=i then p else q) = likelihood p q (List.ofFn w) i := by
  unfold likelihood
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_succ,List.ofFn_succ,ih (fun k : Fin n => w k.succ),List.count_cons,List.length_cons]
    by_cases h : w 0=i
    · simp [h,pow_succ]
      ring
    · have hc := List.count_le_length (l:=List.ofFn (fun k : Fin n => w k.succ)) (a:=i)
      simp only [h,ite_false,beq_iff_eq,Nat.add_zero]
      rw [show (List.ofFn (fun k : Fin n => w k.succ)).length + 1 - (List.ofFn (fun k : Fin n => w k.succ)).count i =
        (List.ofFn (fun k : Fin n => w k.succ)).length - (List.ofFn (fun k : Fin n => w k.succ)).count i + 1 by omega,pow_succ]
      ring

/-- The record likelihood of (27) from actual Lüders branches. -/
public theorem record_likelihood (I : Instrument (Fin N) d d) (A : Fin N → Operator d)
    (R : Operator d) (hr : IsDensityOperator R) (i : Fin N) (p q : ℝ)
    (hp : 0≤p) (hq : 0≤q) (ha : ∀ j, (A j).PosSemidef)
    (hs : ∀ j, A j * R = (((if j=i then p else q) : ℝ) : ℂ) • R)
    (hl : ∀ j X, I.branch j X = CFC.sqrt (A j) * X * CFC.sqrt (A j))
    (n : ℕ) (w : Fin n → Fin N) :
    (repeatBranch I n w R).trace.re = likelihood p q (List.ofFn w) i := by
  let f (j : Fin N) := if j=i then p else q
  have hb (j : Fin N) : I.branch j R = (f j:ℂ) • R := by
    rw [hl]
    exact luders_smul_of_effect_smul _ _ (ha j) hr.1.isHermitian (f j)
      (by unfold f;split <;> assumption) (hs j)
  rw [repeatBranch_scalar I R f hb,trace_smul,hr.2,smul_eq_mul,mul_one,Complex.ofReal_re]
  exact power_law p q i n w

end QatlibQuantumMeasurement.Papers.RuleOfThree20
