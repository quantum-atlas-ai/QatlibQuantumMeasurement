module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# The small-dimensional examples of Section III

A zero difference of two raw outcome probabilities is equivalent to a
zero difference after normalization of the ray. The two signs on each
edge and the Fourier readouts separate every matrix entry.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21.Small

noncomputable section

set_option maxHeartbeats 2000000 in
private lemma solve4 (x14 x23 x32 x41 : ℂ)
    (h0 : -x14 - x23 - x32 - x41 = 0)
    (h1 : -I*x14 + I*x23 - I*x32 + I*x41 = 0)
    (h2 : x14 - x23 - x32 + x41 = 0)
    (h3 : -I*x14 - I*x23 + I*x32 + I*x41 = 0)
    : x14 = 0 ∧ x23 = 0 ∧ x32 = 0 ∧ x41 = 0 := by
  have hs := Complex.I_sq
  grind

set_option maxHeartbeats 2000000 in
private lemma solve6 (x15 x16 x24 x25 x34 x36 x42 x43 x51 x52 x61 x63 : ℂ)
    (h0 : -x15 + x25 + I*x34 - I*x36 + I*x42 + I*x61 = 0)
    (h1 : -I*x16 - I*x24 - I*x43 - x51 + x52 + I*x63 = 0)
    (h2 : -x16 + x24 - x25 + x36 - x43 - x51 = 0)
    (h3 : -x15 - x34 + x42 - x52 - x61 + x63 = 0)
    (h4 : x25 + x36 - x42 + x43 + x51 - x61 = 0)
    (h5 : x15 - x16 - x24 + x34 + x52 + x63 = 0)
    (h6 : -I*x15 + x25 + x34 - I*x36 - I*x42 + I*x61 = 0)
    (h7 : -I*x16 + I*x24 + x43 + I*x51 + x52 + I*x63 = 0)
    (h8 : -I*x16 + x24 - I*x25 + x36 - I*x43 + I*x51 = 0)
    (h9 : -I*x15 + I*x34 + x42 + I*x52 + I*x61 + x63 = 0)
    (h10 : x25 + x36 + I*x42 + x43 + x51 + I*x61 = 0)
    (h11 : x15 - I*x16 - I*x24 + x34 + x52 + x63 = 0)
    : x15 = 0 ∧ x16 = 0 ∧ x24 = 0 ∧ x25 = 0 ∧ x34 = 0 ∧ x36 = 0 ∧ x42 = 0 ∧ x43 = 0 ∧ x51 = 0 ∧ x52 = 0 ∧ x61 = 0 ∧ x63 = 0 := by
  have parts {z : ℂ} (h : z = 0) : z.re = 0 ∧ z.im = 0 := by simp [h]
  obtain ⟨r0,s0⟩ := parts h0
  obtain ⟨r1,s1⟩ := parts h1
  obtain ⟨r2,s2⟩ := parts h2
  obtain ⟨r3,s3⟩ := parts h3
  obtain ⟨r4,s4⟩ := parts h4
  obtain ⟨r5,s5⟩ := parts h5
  obtain ⟨r6,s6⟩ := parts h6
  obtain ⟨r7,s7⟩ := parts h7
  obtain ⟨r8,s8⟩ := parts h8
  obtain ⟨r9,s9⟩ := parts h9
  obtain ⟨r10,s10⟩ := parts h10
  obtain ⟨r11,s11⟩ := parts h11
  simp at r0 s0 r1 s1 r2 s2 r3 s3 r4 s4 r5 s5 r6 s6 r7 s7 r8 s8 r9 s9 r10 s10 r11 s11
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> apply Complex.ext <;> simp only [zero_re,zero_im] <;> linarith

variable {n : ℕ}

private abbrev V (n : ℕ) := Fin n → ℂ
private abbrev M (n : ℕ) := Matrix (Fin n) (Fin n) ℂ

/-- A two-coordinate ray before normalization. -/
@[expose] public def ray (i j : Fin n) (z : ℂ) : Fin n → ℂ :=
  Pi.single i 1 + z • (Pi.single j 1 : Fin n → ℂ)

/-- Matrix element between two (possibly unnormalized) vectors. -/
@[expose] public def elem (X : Matrix (Fin n) (Fin n) ℂ) (u v : Fin n → ℂ) :=
  star u ⬝ᵥ X *ᵥ v

/-- The unnormalized outcome annihilates a difference of two candidates. -/
@[expose] public def vanishes (X : Matrix (Fin n) (Fin n) ℂ) (u : Fin n → ℂ) :=
  elem X u u = 0

private lemma plusL (X : M n) (u v w : V n) :
    elem X (u+v) w = elem X u w + elem X v w := by simp [elem,add_dotProduct]
private lemma plusR (X : M n) (u v w : V n) :
    elem X u (v+w) = elem X u v + elem X u w := by simp [elem,Matrix.mulVec_add,dotProduct_add]
private lemma timesL (X : M n) (u v : V n) (c : ℂ) :
    elem X (c • u) v = star c * elem X u v := by simp [elem,star_smul,smul_dotProduct]
private lemma timesR (X : M n) (u v : V n) (c : ℂ) :
    elem X u (c • v) = c * elem X u v := by simp [elem,Matrix.mulVec_smul,dotProduct_smul]

private lemma unit (X : M n) (i j : Fin n) :
    elem X (Pi.single i 1) (Pi.single j 1) = X i j := by
  have hs : star (Pi.single i 1 : Fin n → ℂ) = Pi.single i 1 := by
    funext j
    by_cases h : j=i <;> simp [h]
  rw [elem,hs,Matrix.mulVec_single_one,single_dotProduct,one_mul];rfl

private lemma rays (X : M n) (i j k l : Fin n) (z t : ℂ) :
    elem X (ray i j z) (ray k l t) = X i k + t*X i l +
      star z*(X j k + t*X j l) := by
  simp only [ray,plusL,plusR,timesL,timesR,unit]
  ring

private lemma edge {X : M n} (hd : ∀ i, X i i = 0) {i j : Fin n}
    (h : vanishes X (ray i j 1)) (k : vanishes X (ray i j I)) :
    X i j = 0 ∧ X j i = 0 := by
  simp [vanishes,rays,hd] at h k
  have hs := Complex.I_sq
  grind

/-- The two additional outcomes of a block in (1). -/
@[expose] public def signs (X : Matrix (Fin n) (Fin n) ℂ) (a b : Fin n → ℂ) :=
  vanishes X (a+b) ∧ vanishes X (a+(-1:ℂ) • b)

private lemma split_signs {X : M n} {a b : V n} (h : signs X a b) :
    elem X a b + elem X b a = 0 := by
  rcases h with ⟨ha,hb⟩
  simp only [vanishes,plusL,timesL,plusR,timesR,star_neg,star_one] at ha hb
  linear_combination ha/2 - hb/2

/-- The three Fourier outcomes in each block of (2). -/
@[expose] public def modes (X : Matrix (Fin n) (Fin n) ℂ) (a b c : Fin n → ℂ) (w : ℂ) :=
  vanishes X (a+b+c) ∧ vanishes X (a+w • b+w^2 • c) ∧ vanishes X (a+w^2 • b+w • c)

private def cyc (X : M n) (a b c : V n) := elem X a b + elem X b c + elem X c a

private theorem split_modes {X : M n} {a b c : V n} {w : ℂ}
    (hw : w^2+w+1 = 0) (hc : star w = w^2) (h : modes X a b c w) :
    cyc X a b c = 0 ∧ cyc X a c b = 0 := by
  let z := w^2
  have hx : star z = w := by rw [show z = star w from hc.symm,star_star]
  have hwz : w*z=1 := by dsimp [z];linear_combination (w-1)*hw
  have hz : z*z=w := by rw [show z = w*w by exact pow_two w,← mul_assoc,
    show w*w*w = 1 from by linear_combination (w-1)*hw,one_mul]
  have hn : w-z ≠ 0 := by
    intro he
    have he' : w = w^2 := sub_eq_zero.mp he
    have h0 : (3:ℂ) = 0 := by linear_combination (-2*w+3)*hw + (-2*w-1)*he'
    norm_num at h0
  let D := elem X a a + elem X b b + elem X c c
  let U := cyc X a b c
  let W := cyc X a c b
  rcases h with ⟨h0,h1,h2⟩
  change elem X (a+w • b+z • c) _ = 0 at h1
  change elem X (a+z • b+w • c) _ = 0 at h2
  have hs : star w = z := hc
  have hww : w*w = z := (pow_two _).symm
  have hzw : z*w = 1 := (mul_comm _ _).trans hwz
  have he : D + U + W = 0 := by
    simp only [vanishes,plusL,plusR] at h0
    dsimp [D,U,W,cyc]
    linear_combination h0
  have hf : D + w*U + z*W = 0 := by
    change elem X (a+w • b+z • c) (a+w • b+z • c) = 0 at h1
    simp only [plusL,plusR,timesR,timesL,hx,hs,mul_add,← mul_assoc,hz,hww,hwz,hzw] at h1
    dsimp [D,U,W,cyc]
    linear_combination h1
  have hg : D + z*U + w*W = 0 := by
    change elem X (a+z • b+w • c) (a+z • b+w • c) = 0 at h2
    simp only [plusL,plusR,timesR,timesL,hx,hs,mul_add,← mul_assoc,hz,hww,hwz,hzw] at h2
    dsimp [D,U,W,cyc]
    linear_combination h2
  have hu := sub_eq_zero.mp ((mul_eq_zero.mp
    (show (w-z)*(U-W)=0 by linear_combination hf-hg)).resolve_left hn)
  have ht : W = 0 := by
    rw [hu] at he hf
    change z+w+1=0 at hw
    linear_combination he/3 - hf/3 + W/3 * hw
  exact ⟨hu.trans ht,ht⟩

/-- One of the four noncomputational settings in (1). -/
@[expose] public def block4 (X : Matrix (Fin 4) (Fin 4) ℂ) (i j k l : Fin 4) (z t : ℂ) :=
  vanishes X (ray i j z) ∧ vanishes X (ray k l z) ∧
    signs X (ray i j (-z)) (t • ray k l (-z))

set_option maxHeartbeats 1600000 in
/-- The outcome differences in (1) force a zero matrix, including its off-diagonal entries. -/
public theorem four_complete (X : Matrix (Fin 4) (Fin 4) ℂ)
    (hd : ∀ i, X i i = 0)
    (b0 : block4 X 0 1 2 3 1 1)
    (b1 : block4 X 0 2 1 3 1 I)
    (b2 : block4 X 0 1 2 3 I I)
    (b3 : block4 X 0 2 1 3 I 1) : X = 0 := by
  obtain ⟨p00,p01,m0⟩ := b0
  obtain ⟨p10,p11,m1⟩ := b1
  obtain ⟨p20,p21,m2⟩ := b2
  obtain ⟨p30,p31,m3⟩ := b3
  obtain ⟨e12,e21⟩ := edge hd p00 p20
  obtain ⟨e34,e43⟩ := edge hd p01 p21
  obtain ⟨e13,e31⟩ := edge hd p10 p30
  obtain ⟨e24,e42⟩ := edge hd p11 p31
  have f0 := split_signs m0
  have f1 := split_signs m1
  have f2 := split_signs m2
  have f3 := split_signs m3
  simp only [timesL,timesR,rays,e12,e21,e34,e43,e13,e31,e24,e42,
    star_neg,star_one,Complex.star_def,conj_I,mul_add,neg_mul,mul_neg,neg_neg,
    ← mul_assoc,I_mul_I,one_mul,mul_zero,add_zero,zero_add]
    at f0 f1 f2 f3
  obtain ⟨e14,e23,e32,e41⟩ := solve4
    (X 0 3) (X 1 2) (X 2 1) (X 3 0)
    (by linear_combination f0) (by linear_combination f1) (by linear_combination f2)
    (by linear_combination f3)
  ext i j
  change X i j = 0
  fin_cases i <;> fin_cases j <;> first | exact hd _ | assumption

/-- One of the six noncomputational settings in (2).
The extra phase t on the third ray is i in the first block. -/
@[expose] public def block6 (X : Matrix (Fin 6) (Fin 6) ℂ) (i j k l p q : Fin 6)
    (z t w : ℂ) :=
  vanishes X (ray i j z) ∧ vanishes X (ray k l z) ∧ vanishes X (ray p q z) ∧
    modes X (ray i j (-z)) (ray k l (-z)) (t • ray p q (-z)) w

set_option maxHeartbeats 1600000 in
/-- The outcome differences in (2) force a zero matrix, including its off-diagonal entries. -/
public theorem six_complete (X : Matrix (Fin 6) (Fin 6) ℂ)
    (w : ℂ) (hw : w^2+w+1 = 0) (hc : star w = w^2)
    (hd : ∀ i, X i i = 0)
    (b0 : block6 X 0 1 2 4 3 5 1 I w)
    (b1 : block6 X 0 2 1 5 3 4 1 1 w)
    (b2 : block6 X 0 3 1 2 4 5 1 1 w)
    (b3 : block6 X 0 1 2 4 3 5 I 1 w)
    (b4 : block6 X 0 2 1 5 3 4 I 1 w)
    (b5 : block6 X 0 3 1 2 4 5 I 1 w) : X = 0 := by
  obtain ⟨p00,p01,p02,m0⟩ := b0
  obtain ⟨p10,p11,p12,m1⟩ := b1
  obtain ⟨p20,p21,p22,m2⟩ := b2
  obtain ⟨p30,p31,p32,m3⟩ := b3
  obtain ⟨p40,p41,p42,m4⟩ := b4
  obtain ⟨p50,p51,p52,m5⟩ := b5
  obtain ⟨e12,e21⟩ := edge hd p00 p30
  obtain ⟨e35,e53⟩ := edge hd p01 p31
  obtain ⟨e46,e64⟩ := edge hd p02 p32
  obtain ⟨e13,e31⟩ := edge hd p10 p40
  obtain ⟨e26,e62⟩ := edge hd p11 p41
  obtain ⟨e45,e54⟩ := edge hd p12 p42
  obtain ⟨e14,e41⟩ := edge hd p20 p50
  obtain ⟨e23,e32⟩ := edge hd p21 p51
  obtain ⟨e56,e65⟩ := edge hd p22 p52
  obtain ⟨f0,f1⟩ := split_modes hw hc m0
  obtain ⟨f2,f3⟩ := split_modes hw hc m1
  obtain ⟨f4,f5⟩ := split_modes hw hc m2
  obtain ⟨f6,f7⟩ := split_modes hw hc m3
  obtain ⟨f8,f9⟩ := split_modes hw hc m4
  obtain ⟨f10,f11⟩ := split_modes hw hc m5
  simp only [cyc,timesL,timesR,rays,e12,e21,e35,e53,e46,e64,e13,e31,e26,e62,e45,e54,e14,e41,e23,e32,e56,e65,
    star_neg,star_one,Complex.star_def,conj_I,mul_add,neg_mul,mul_neg,neg_neg,
    ← mul_assoc,I_mul_I,one_mul,mul_zero,add_zero,zero_add]
    at f0 f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11
  obtain ⟨e15,e16,e24,e25,e34,e36,e42,e43,e51,e52,e61,e63⟩ := solve6
    (X 0 4) (X 0 5) (X 1 3) (X 1 4) (X 2 3) (X 2 5) (X 3 1) (X 3 2) (X 4 0) (X 4 1) (X 5 0) (X 5 2)
    (by linear_combination f0) (by linear_combination f1) (by linear_combination f2)
    (by linear_combination f3) (by linear_combination f4) (by linear_combination f5)
    (by linear_combination f6) (by linear_combination f7) (by linear_combination f8)
    (by linear_combination f9) (by linear_combination f10) (by linear_combination f11)
  ext i j
  change X i j = 0
  fin_cases i <;> fin_cases j <;> first | exact hd _ | assumption

/-- The printed rays in coordinate order f, before normalization. -/
@[expose] public def setting4 (f : Fin 4 → Fin 4) (z t : ℂ) :
    Fin 4 → Fin 4 → ℂ :=
  ![(ray (f 0) (f 1) z),
    (ray (f 2) (f 3) z),
    (ray (f 0) (f 1) (-z))+(t • (ray (f 2) (f 3) (-z))),
    (ray (f 0) (f 1) (-z))+(-1:ℂ) • (t • (ray (f 2) (f 3) (-z)))]

set_option maxHeartbeats 1800000 in
/-- Orthogonality and the normalization factors of every block in (1). -/
public theorem gram4 (f : Fin 4 → Fin 4) (hf : Function.Injective f)
    (z t : ℂ) (hz : star z*z=1) (ht : star t*t=1) :
    ∀ i j, elem 1 (setting4 f z t i) (setting4 f z t j) =
      if i=j then (if i < 2 then 2 else 4) else 0 := by
  have hu (i j) : (1 : Matrix (Fin 4) (Fin 4) ℂ) (f i) (f j) =
      if i=j then 1 else 0 := by simp [Matrix.one_apply,hf.eq_iff]
  simp only [Complex.star_def] at hz ht
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [setting4,plusL,plusR,timesL,timesR,rays,hu,hz,-neg_smul] <;> grind

/-- The printed rays in coordinate order f, before normalization. -/
@[expose] public def setting6 (f : Fin 6 → Fin 6) (z t w : ℂ) :
    Fin 6 → Fin 6 → ℂ :=
  ![(ray (f 0) (f 1) z),
    (ray (f 2) (f 3) z),
    (ray (f 4) (f 5) z),
    (ray (f 0) (f 1) (-z))+(ray (f 2) (f 3) (-z))+(t • (ray (f 4) (f 5) (-z))),
    (ray (f 0) (f 1) (-z))+w • (ray (f 2) (f 3) (-z))+w^2 • (t • (ray (f 4) (f 5) (-z))),
    (ray (f 0) (f 1) (-z))+w^2 • (ray (f 2) (f 3) (-z))+w • (t • (ray (f 4) (f 5) (-z)))]

set_option maxHeartbeats 1800000 in
/-- Orthogonality and the normalization factors of every block in (2). -/
public theorem gram6 (f : Fin 6 → Fin 6) (hf : Function.Injective f)
    (z t w : ℂ) (hz : star z*z=1) (ht : star t*t=1)
    (hw : w^2+w+1=0) (hc : star w=w^2) :
    ∀ i j, elem 1 (setting6 f z t w i) (setting6 f z t w j) =
      if i=j then (if i < 3 then 2 else 6) else 0 := by
  have hu (i j) : (1 : Matrix (Fin 6) (Fin 6) ℂ) (f i) (f j) =
      if i=j then 1 else 0 := by simp [Matrix.one_apply,hf.eq_iff]
  simp only [Complex.star_def] at hz ht hc
  intro i j
  fin_cases i <;> fin_cases j <;>
    norm_num [setting6,plusL,plusR,timesL,timesR,rays,hu,hz,-neg_smul] <;> grind

/-- Scaling a nonzero ray to unit length leaves the nullspace equations unchanged. -/
public theorem normalize_iff (X : Matrix (Fin n) (Fin n) ℂ) (v : Fin n → ℂ)
    (c : ℂ) (hc : c ≠ 0) : vanishes X (c • v) ↔ vanishes X v := by
  simp [vanishes,timesL,timesR,hc]

end
end QatlibQuantumMeasurement.Papers.ProjectiveIC21.Small
