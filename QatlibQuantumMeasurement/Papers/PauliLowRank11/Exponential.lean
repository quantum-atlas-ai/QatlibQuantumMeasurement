module

public import QatlibQuantumMeasurement.Papers.PauliLowRank11.Tails

/-!
# Integer choice of the deviation parameter in (34)

The floor of √λ/B makes s integral in (33). The same choice keeps
the error threshold below 1/10 and gives an exponential in λ.
-/

open Real

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling

private lemma small {s q C B l : ℝ} (hs : 1≤s) (hq : 0≤q) (hc : 0<C) (hb : 1≤B)
    (hl : B*s ≤ √l) (hh : 10 * (4*(1+8*q+16*√q) + (q+1)/C^2) ≤ B) :
    (1+8*q+16*√q*s)*2*(1/l+1/√l) + (q+s^2)/(l*C^2) ≤ 1/10 := by
  have hB : 0<B := by linarith
  have hS : 0<s := by linarith
  have hl' : 0<l := sqrt_pos.mp (lt_of_lt_of_le (by positivity) hl)
  have h1 : 1≤√l := le_trans (one_le_mul_of_one_le_of_one_le hb hs) hl
  have hv : √l ≤ l := by nlinarith [sq_sqrt hl'.le]
  have he : 1/l+1/√l ≤ 2/(B*s) := by
    rw [show (2:ℝ)=1+1 by norm_num,add_div]
    exact add_le_add (one_div_le_one_div_of_le (by positivity) (hl.trans hv))
      (one_div_le_one_div_of_le (by positivity) hl)
  have hw : B*s^2 ≤ l := by
    calc
      _ ≤ (B*s)^2 := by rw [mul_pow];gcongr;exact le_self_pow₀ hb (by decide)
      _ ≤ _ := by nlinarith [sq_sqrt hl'.le,mul_pos hB hS]
  calc
    _ ≤ ((1+8*q+16*√q)*s)*2*(2/(B*s)) + ((q+1)*s^2)/(B*s^2*C^2) := by
      refine add_le_add (mul_le_mul ?_ he (by positivity) (by positivity))
        (div_le_div₀ (by positivity) ?_ (by positivity)
          (mul_le_mul_of_nonneg_right hw (sq_nonneg _)))
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n:=2)) hq]
    _ = (4*(1+8*q+16*√q)+(q+1)/C^2)/B := by field_simp;ring
    _ ≤ _ := (div_le_iff₀ hB).mpr (by linarith)

/-- Equation (34) from the integer-parameter family (33). The
constant in the exponent is explicit and uniform in λ. -/
public theorem exponential {f : ℝ → ℝ} {q C : ℝ} (hq : 0≤q) (hc : 0<C)
    (hm : Antitone f) {B l : ℝ} (hb : 1≤B)
    (hh : 10*(4*(1+8*q+16*√q)+(q+1)/C^2) ≤ B) (hl : B^2 ≤ l)
    (h : ∀ s : ℕ, 1≤s →
      f ((1+8*q+16*√q*s)*2*(1/l+1/√l)+(q+(s:ℝ)^2)/(l*C^2)) ≤
        2*(2+exp (-q))*exp (-((s:ℝ)^2))) :
    f (1/10) ≤ 2*(2+exp (-q))*exp (-l/(4*B^2)) := by
  have hp : 0<B := by linarith
  have ht : B≤√l := (Real.le_sqrt hp.le (by nlinarith)).mpr hl
  let s := ⌊√l/B⌋₊
  have hs : 1 ≤ s := Nat.le_floor (by rw [Nat.cast_one];exact (one_le_div hp).mpr ht)
  have hS : 1 ≤ (s:ℝ) := by exact_mod_cast hs
  have hlo : B*s ≤ √l := by
    rw [mul_comm]
    exact (le_div_iff₀ hp).mp (Nat.floor_le (by positivity))
  have hhi : √l < 2*B*s := by
    have he : √l < ((s:ℝ)+1)*B := (div_lt_iff₀ hp).mp (Nat.lt_floor_add_one _)
    nlinarith
  refine (hm (small hS hq hc hb hlo hh)).trans ((h s hs).trans ?_)
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_sqrt (by nlinarith : 0 ≤ l),
    pow_le_pow_left₀ (sqrt_nonneg _) hhi.le 2]

end QatlibQuantumMeasurement.Papers.PauliLowRank11.Sampling
