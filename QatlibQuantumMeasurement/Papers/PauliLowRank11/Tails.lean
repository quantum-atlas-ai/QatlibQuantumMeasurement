module

public import QatlibQuantumMeasurement.Papers.PauliLowRank11.Symmetrization

/-!
# Deviation from the iid mean and the independent-copy bound

Equations (28)–(33) with the Ledoux–Talagrand estimate (31) as input.
-/

open Real Finset
open scoped Classical
open Qatlib.Concepts.MonteCarloMean.FinDistBounds

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling

noncomputable section

variable {α E : Type*} [Fintype α] [SeminormedAddCommGroup E]

/-- Probability of a norm deviation in a finite experiment. -/
@[expose] public def tail (p : FinDist α) (Z : α → E) (u : ℝ) :=
  ∑ a, if u ≤ ‖Z a‖ then p.prob a else 0

/-- Two independent draws from the experiment. -/
@[expose] public def double (p : FinDist α) : FinDist (α × α) where
  prob z := p.prob z.1 * p.prob z.2
  nonneg z := mul_nonneg (p.nonneg _) (p.nonneg _)
  sum_one := by simp [Fintype.sum_prod_type,← mul_sum,p.sum_one]

/-- The mean bound (28) and a version of (30) including equality at
the threshold. The proof averages over an independent record. -/
public theorem independent_copy (p : FinDist α) (Z : α → E) {a : ℝ} (ha : 0<a)
    (hm : ∑ i, p.prob i * ‖Z i‖ ≤ a) :
    (∑ x, (double p).prob x * ‖Z x.1 - Z x.2‖) ≤ 2*a ∧
    ∀ u, tail p Z (2*a+u) ≤ 2 * tail (double p) (fun x => Z x.1 - Z x.2) u := by
  constructor
  · simp only [double,Fintype.sum_prod_type]
    calc
      _ ≤ ∑ i, ∑ j, p.prob i * p.prob j * (‖Z i‖+‖Z j‖) :=
        sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left
          (norm_sub_le _ _) (mul_nonneg (p.nonneg _) (p.nonneg _))
      _ ≤ _ := by
        simp only [mul_add,sum_add_distrib]
        rw [sum_comm (f:=fun i j => p.prob i*p.prob j*‖Z j‖)]
        simp only [← sum_mul,← mul_sum,p.sum_one,mul_one,one_mul]
        linarith
  intro u
  simp only [tail,double,Fintype.sum_prod_type]
  rw [mul_sum]
  refine sum_le_sum fun i _ => ?_
  split
  next hi =>
    have he (j : α) : 2*a*p.prob j ≤ p.prob j*‖Z j‖ +
        2*a*(if u ≤ ‖Z i - Z j‖ then p.prob j else 0) := by
      split
      · exact le_add_of_nonneg_left (mul_nonneg (p.nonneg _) (norm_nonneg _))
      · next hj =>
        rw [mul_zero,add_zero,mul_comm]
        apply mul_le_mul_of_nonneg_left _ (p.nonneg j)
        linarith [norm_le_norm_sub_add (Z i) (Z j)]
    have hh := sum_le_sum (s:=univ) fun j _ => he j
    rw [← mul_sum,p.sum_one,mul_one,sum_add_distrib,← mul_sum] at hh
    have ht : 1 ≤ 2 * ∑ j, if u ≤ ‖Z i-Z j‖ then p.prob j else 0 := by
      apply le_of_mul_le_mul_left _ ha
      linarith
    have hx := mul_le_mul_of_nonneg_left ht (p.nonneg i)
    rw [mul_one,mul_left_comm,mul_sum] at hx
    simpa only [mul_ite,mul_zero] using hx
  next =>
    refine mul_nonneg (by norm_num) (sum_nonneg fun j _ => ?_)
    split
    · exact mul_nonneg (p.nonneg _) (p.nonneg _)
    · exact le_rfl

/-- The iid law of the ordered sampling records, including collisions. -/
@[expose] public def records (p : FinDist α) (m : ℕ) : FinDist (Fin m → α) where
  prob := p.probOf
  nonneg z := prod_nonneg fun i _ => p.nonneg (z i)
  sum_one := p.sum_probOf m

variable [NormedSpace ℝ E]

/-- The threshold and probability in (33) for the actual centered sum.
The Rademacher input is the scaled fixed-record hypothesis from (20).
The second input is the cited concentration theorem (31) at the chosen
q, s and with R bounding one symmetrized summand. -/
public theorem deviation (p : FinDist α) (X : α → E) {d r m : ℕ} (hd : 2≤d) (hr : 1≤r)
    {C K lam : ℝ} (hC : 0<C) (hK : 0<K) (hl : 1≤lam)
    (hm : lam * (4*C^2*(d:ℝ)*(r:ℝ)*K^2*(Real.log d)^6) ≤ (m:ℝ))
    (hc : ‖center p X m‖ ≤ 1)
    (hR : ∀ z : Fin m → α, ((∑ s : Fin m → Bool, ‖signed X s z‖) / (2:ℝ)^m) ≤
      √(‖total X z‖) * (√r * C * K * (Real.log d)^3) * √((d:ℝ)/m))
    {C7 : ℝ} (h7 : 0 ≤ C7) {q s : ℕ} (hq : exp 1*C7 ≤ (q:ℝ)) (hq1 : 1 ≤ q) :
    let P := records p m
    let Z := fun z : Fin m → α => total X z - center p X m
    let Y := fun z : (Fin m → α) × (Fin m → α) => Z z.1-Z z.2
    let t := 16*√q*s
    let R := 1/(lam*2*C^2)
    let a := 1/lam+1/√lam
    tail (double P) Y ((8*q+t)*(∑ z, (double P).prob z*‖Y z‖) + 2*R*(q+(s:ℝ)^2)) ≤
      (C7/q)^(q+s^2) + 2*exp (-(t^2)/(256*q)) →
    tail P Z ((1+8*q+t)*2*a + (q+(s:ℝ)^2)/(lam*C^2)) ≤
      2*(2+exp (-(q:ℝ)))*exp (-((s:ℝ)^2)) := by
  intro P Z Y t R a htail
  have h0 : 0<lam := by linarith
  have ha : 0<a := by unfold a;positivity
  obtain ⟨he,hg⟩ := independent_copy P Z ha (mean_rip p X hd hr hC hK hl hm hc hR)
  let u := (8*q+t)*(∑ z, (double P).prob z*‖Y z‖) + 2*R*(q+(s:ℝ)^2)
  have ht : 2*a+u ≤ (1+8*q+t)*2*a + (q+(s:ℝ)^2)/(lam*C^2) := by
    have hp : 0 ≤ 8*(q:ℝ)+t := by unfold t;positivity
    have hx : 2*R*(q+(s:ℝ)^2) = (q+(s:ℝ)^2)/(lam*C^2) := by unfold R;ring
    unfold u
    rw [hx]
    unfold Y
    linarith [mul_le_mul_of_nonneg_left he hp]
  refine le_trans ?_ ((hg u).trans ?_)
  · refine sum_le_sum fun z _ => ?_
    split
    · next hz => rw [ite_eq_left (ht.trans hz)]
    · split
      · exact P.nonneg _
      · exact le_rfl
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (htail.trans (concentration_tail_assembly_eq32_eq34 h7 hq hq1 (s:=s))) (by norm_num)

end
end QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling
