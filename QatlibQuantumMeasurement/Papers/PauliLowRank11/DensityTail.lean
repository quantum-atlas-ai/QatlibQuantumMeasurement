module

public import QatlibQuantumMeasurement.Papers.CSQST10.GolfingAndNoiseRobustness
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Tactic.NoncommRing

/-!
# A uniform density-matrix obstruction to (7)–(8)

In the noiseless case allowed in footnote 3, a missing traceless
Pauli word gives two physical matrices with the same measured entries.
Their Frobenius distance is exactly 2/√d. At r=d^(3/4), the stated
C₁/r bound is smaller than half this distance for large d and the
claimed sample count still leaves a word unmeasured.
-/

open Matrix Real Filter
open scoped ComplexOrder Matrix.Norms.Frobenius

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11.Obstruction

open QatlibQuantumMeasurement.Papers.CSQST10

noncomputable section

variable {n m : ℕ}
local notation "M" => Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ

private lemma energy (P : M) : ‖P‖^2 = (P*Pᴴ).trace.re := by
  rw [frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  simp [trace,mul_apply,Complex.re_sum,Complex.mul_conj]
  simp [Complex.normSq_eq_norm_sq]

private lemma orth {a b : Fin n → Fin 4} (h : a ≠ b) :
    (pauliWMat a * pauliWMat b).trace = 0 := by
  have hp := pauliW_parseval_real (pauliWMat a)
  have ht : (∑ x, ∑ y, ‖pauliWMat a x y‖^2) = (2:ℝ)^n := by
    have he := energy (pauliWMat a)
    rw [pauliW_hermitian,pauliW_sq_eq_one,frobenius_norm_def,← Real.sqrt_eq_rpow,
      Real.sq_sqrt (by positivity)] at he
    have heq : (1:M).trace = (↑((2:ℝ)^n):ℂ) := by simp
    rw [heq,Complex.ofReal_re] at he
    simpa using he
  rw [ht,Fintype.card_fin,← Finset.sum_erase_add _ _ (Finset.mem_univ a)] at hp
  have hd : ‖hsInner (pauliWMat a) (pauliWMat a)‖^2 = (2:ℝ)^n * 2^n := by
    rw [hsInner_eq_trace,pauliW_sq_eq_one]
    simp [pow_two]
  rw [hd] at hp
  have hz := Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
    sq_nonneg ‖hsInner (pauliWMat a) (pauliWMat i)‖) |>.mp
      (add_right_cancel (hp.trans (zero_add _).symm))
  simpa [hsInner_eq_trace] using hz b (Finset.mem_erase.mpr ⟨h.symm,Finset.mem_univ _⟩)

private lemma zero_word : pauliWMat (0 : Fin n → Fin 4) = 1 := by
  ext x y
  simp only [pauliWMat,pauliW,Pi.zero_apply,show pauli1 0 = 1 by rfl,Matrix.one_apply]
  by_cases h : x=y
  · subst x;simp
  obtain ⟨i,hi⟩ := Function.ne_iff.mp h
  rw [ite_eq_right h]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

private lemma plus (P : M) (hs : Pᴴ = P) (hu : P*P = 1) : (1+P).PosSemidef := by
  have h := posSemidef_conjTranspose_mul_self (1+P)
  rw [conjTranspose_add,conjTranspose_one,hs,add_mul,one_mul,mul_add,mul_one,hu,
    add_comm P 1,← two_smul ℝ] at h
  simpa [smul_smul] using h.smul (show (0:ℝ) ≤ 1/2 by norm_num)

/-- Any ordered list, with or without replacement, misses a traceless
word if m+1<d². Every estimate from the common data makes error at
least 1/√d on one of the two density matrices. -/
public theorem density_pair (S : Fin m → Fin n → Fin 4) (hm : m+1 < 4^n) :
    ∃ A B : M, A.PosSemidef ∧ A.trace = 1 ∧ B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i, (A*pauliWMat (S i)).trace = (B*pauliWMat (S i)).trace) ∧
      ∀ Y : M, 1/√((2:ℝ)^n) ≤ ‖Y-A‖ ∨ 1/√((2:ℝ)^n) ≤ ‖Y-B‖ := by
  let T : Option (Fin m) → Fin n → Fin 4 := fun o => o.elim 0 S
  have h : ¬Function.Surjective T := by
    intro ht
    exact hm.not_ge (by simpa [Fintype.card_fun] using Fintype.card_le_of_surjective T ht)
  obtain ⟨a,ha⟩ := not_forall.mp h
  have he (i) : a ≠ S i := fun h => ha ⟨some i,h.symm⟩
  have ht : (pauliWMat a).trace = 0 := by
    simpa [zero_word] using orth (a:=a) (b:=0) (fun h => ha ⟨none,h.symm⟩)
  let P := pauliWMat a
  let d := (2:ℝ)^n
  have hd : 0 < d := by unfold d;positivity
  have hq : (1:M).trace = (d:ℂ) := by simp [d]
  have hs : Pᴴ = P := pauliW_hermitian _
  have hu : P*P = 1 := pauliW_sq_eq_one _
  have htr : P.trace = 0 := ht
  let A := d⁻¹ • (1+P)
  let B := d⁻¹ • (1+ -P)
  refine ⟨A,B,(plus P hs hu).smul (inv_nonneg.mpr hd.le),?_,
    (plus (-P) (by simp [hs]) (by simp [hu])).smul (inv_nonneg.mpr hd.le),?_,?_,?_⟩
  · simp [A,trace_smul,trace_add,hq,htr,Complex.real_smul,hd.ne']
  · simp [B,trace_smul,trace_add,hq,htr,Complex.real_smul,hd.ne']
  · intro i
    have hx : (P*pauliWMat (S i)).trace = 0 := orth (he i)
    simp [A,B,add_mul,trace_smul,trace_add,hx]
  · intro Y
    have hp : ‖P‖ = √d := by
      rw [← Real.sqrt_sq (norm_nonneg P),energy,hs,hu,hq,Complex.ofReal_re]
    have hn : ‖A-B‖ = 2/√d := by
      have he : A-B = (d⁻¹:ℝ) • ((2:ℝ) • P) := by
        unfold A B
        rw [← smul_sub,two_smul];abel_nf
      rw [he,norm_smul,norm_smul,hp,Real.norm_of_nonneg (by positivity),
        Real.norm_of_nonneg (by positivity)]
      field_simp
      rw [Real.sq_sqrt hd.le]
    have hy := norm_sub_le_norm_sub_add_norm_sub A Y B
    rw [hn,norm_sub_rev A Y] at hy
    change 1/√d ≤ ‖Y-A‖ ∨ 1/√d ≤ ‖Y-B‖
    by_contra! he
    rw [show 2/√d = 1/√d + 1/√d by ring] at hy
    exact (add_lt_add he.1 he.2).not_ge hy

private lemma counts (C D : ℝ) : ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (m:ℝ) ≤ C * (2:ℝ)^(3*k) * 2^(4*k) * log (2^(4*k))^6 + 1 →
      m+1 < 4^(4*k) ∧ D/2^(3*k) < 1/√((2:ℝ)^(4*k)) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 6 (show (1:ℝ)<2 by norm_num)).const_mul
    (C*(4*log 2)^6)
  rw [mul_zero] at h
  have ht := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ)<2 by norm_num)
  filter_upwards [h.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
    ht.eventually (eventually_gt_atTop (max 4 D))] with k hk hu m hm
  let t := (2:ℝ)^k
  obtain ⟨h4,hD⟩ := max_lt_iff.mp (show max 4 D < t from hu)
  have ht0 : 0<t := by linarith
  have hc : C*(4*log 2)^6*(k:ℝ)^6 < 1/2*t := by
    change C*(4*log 2)^6*((k:ℝ)^6/t)<1/2 at hk
    rwa [← div_lt_iff₀ ht0,mul_div_assoc]
  have h3 : (2:ℝ)^(3*k)=t^3 := by rw [Nat.mul_comm,pow_mul]
  have h8 : (2:ℝ)^(4*k)=t^4 := by rw [Nat.mul_comm,pow_mul]
  constructor
  · have ha : (4:ℝ)^(4*k) = t^8 := by
      rw [show (4:ℝ)=2^2 by norm_num,← pow_mul,show 2*(4*k)=k*8 by ring,pow_mul]
    rw [Real.log_pow,h3,h8] at hm
    push_cast at hm
    have hb : (m:ℝ) + 1 < (4:ℝ)^(4*k) := by
      rw [ha]
      have hz : 4 < t^8 := h4.trans_le (le_self_pow₀ (by linarith) (by decide))
      linarith [mul_lt_mul_of_pos_right hc (show 0<t^7 by positivity)]
    exact_mod_cast hb
  · rw [h3,h8,show t^4=(t^2)^2 by ring,sqrt_sq (sq_nonneg t)]
    field_simp
    exact hD

/-- At the sample count of Proposition 2.2, for every pair of absolute
constants C,D, two valid density matrices defeat the claimed noiseless
uniform error bound D/r. This includes rounding up the sample count. -/
public theorem uniform_bound_fails (C D : ℝ) :
    ∀ᶠ k : ℕ in atTop, ∀ m : ℕ,
    (m:ℝ) ≤ C * (2:ℝ)^(3*k) * 2^(4*k) * log (2^(4*k))^6 + 1 →
    ∀ S : Fin m → Fin (4*k) → Fin 4,
    ∃ A B : Matrix (Fin (4*k) → Fin 2) (Fin (4*k) → Fin 2) ℂ,
      A.PosSemidef ∧ A.trace = 1 ∧ B.PosSemidef ∧ B.trace = 1 ∧
      (∀ i, (A*pauliWMat (S i)).trace = (B*pauliWMat (S i)).trace) ∧
      ∀ Y, D/2^(3*k) < ‖Y-A‖ ∨ D/2^(3*k) < ‖Y-B‖ := by
  filter_upwards [counts C D] with k hk m hm S
  obtain ⟨hg,he⟩ := hk m hm
  obtain ⟨A,B,ha,hta,hb,htb,hs,hy⟩ := density_pair S hg
  exact ⟨A,B,ha,hta,hb,htb,hs,fun Y => (hy Y).imp (fun h => he.trans_le h)
    (fun h => he.trans_le h)⟩

end
end QatlibQuantumMeasurement.Papers.PauliLowRank11.Obstruction
