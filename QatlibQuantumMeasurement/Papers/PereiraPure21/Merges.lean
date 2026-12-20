module

public import QatlibQuantumMeasurement.Papers.PereiraPure21.FirstPhase
public import QatlibQuantumMeasurement.Papers.VerdeilPure22.Parallel

/-! ## Equations (10)–(15), including zero children

We allow the two independent analyzers to be chosen separately at
every node. The data are the actual intensities on prefix subvectors.
-/

@[expose] public section
open Complex
open QatlibQuantumMeasurement.Papers.VerdeilPure22
open QatlibQuantumMeasurement.Papers.MinimalONB23

namespace QatlibQuantumMeasurement.Papers.PereiraPure21

noncomputable section
variable {n : ℕ}

/-- Rows of the single-qubit change of basis in Fig. 1. -/
def analyzer (s : Setting) (b : Fin 2) : Fin 2 → ℂ :=
  if b = 0 then ![(s.u : ℂ), (s.v : ℂ) * star (phase s.angle)]
  else ![(s.v : ℂ), -(s.u : ℂ) * star (phase s.angle)]

def leftTerm (s : Setting) (x : Bits (n+1) → ℂ) :=
  analyzer s 0 0 * row (analyzer s 1) (part x 0)

def rightTerm (s : Setting) (x : Bits (n+1) → ℂ) :=
  analyzer s 0 1 * row (analyzer s 1) (part x 1)

/-- Squared overlap with (4) at the current prefix. -/
def born (s : Setting) (x : Bits (n+1) → ℂ) := normSq (leftTerm s x + rightTerm s x)

/-- The two nonzero analyzer weights are included in the row. -/
def coefficient (s : Setting) (x : Bits (n+1) → ℂ) := star (leftTerm s x) * rightTerm s x

def matched (S : Set Setting) : (n : ℕ) → (Bits n → ℂ) → (Bits n → ℂ) → Prop
  | 0, x, y => normSq (x ![]) = normSq (y ![])
  | n+1, x, y => matched S n (part x 0) (part y 0) ∧ matched S n (part x 1) (part y 1) ∧
    ∀ s ∈ S, born s x = born s y

def solvable (S : Set Setting) : (n : ℕ) → (Bits n → ℂ) → Prop
  | 0, _ => True
  | n+1, x => solvable S n (part x 0) ∧ solvable S n (part x 1) ∧
    (part x 0 = 0 ∨ part x 1 = 0 ∨ ∃ s ∈ S, ∃ t ∈ S, (coefficient s x * star (coefficient t x)).im ≠ 0)

private theorem scale_row (v : Fin 2 → ℂ) {a : ℂ} {x y : Bits n → ℂ}
    (h : ∀ i, y i = a*x i) : row v y = a * row v x := by
  rw [row,row,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [h]; ring

private theorem equation {a b : ℂ} {x y : Bits (n+1) → ℂ}
    (ha : normSq a = 1) (hb : normSq b = 1)
    (hl : ∀ i, part y 0 i = a * part x 0 i) (hr : ∀ i, part y 1 i = b * part x 1 i)
    (s : Setting) (hm : born s x = born s y) :
    (1 * coefficient s x).re = (star a*b*coefficient s x).re := by
  have h₁ : leftTerm s y = a * leftTerm s x := by
    rw [leftTerm,leftTerm,scale_row _ hl]
    ring
  have h₂ : rightTerm s y = b * rightTerm s x := by
    rw [rightTerm,rightTerm,scale_row _ hr]
    ring
  have he (u v : ℂ) : normSq (u+v) = normSq u + normSq v + 2*(star u*v).re := by
    simpa using normSq_add_phase_mul u v 1 (by simp)
  rw [born,born,h₁,h₂,he,he,normSq_mul,normSq_mul,ha,hb,star_mul,
    show star (leftTerm s x) * star a * (b * rightTerm s x) =
      star a*b*(star (leftTerm s x)*rightTerm s x) by ring] at hm
  rw [coefficient, one_mul]
  linarith

/-- Conditional recovery, allowing whole subvectors to vanish at any level. -/
theorem inductive_recovery {S : Set Setting} {x y : Bits n → ℂ}
    (hs : solvable S n x) (hm : matched S n x y) :
    ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a * x i := by
  induction n with
  | zero =>
    rw [matched] at hm
    by_cases hx : x ![] = 0
    · have hy : y ![] = 0 := by simpa [hx] using hm.symm
      exact ⟨1,by simp, fun i => by rw [Subsingleton.elim i ![], hx, hy, mul_zero]⟩
    · exact ⟨y ![] / x ![], by rw [normSq_div, ← hm, div_self (normSq_pos.mpr hx).ne'],
        fun i => by rw [Subsingleton.elim i ![], div_mul_cancel₀ _ hx]⟩
  | succ n ih =>
    rw [matched] at hm
    rw [solvable] at hs
    obtain ⟨a,ha,hl⟩ := ih hs.1 hm.1
    obtain ⟨b,hb,hr⟩ := ih hs.2.1 hm.2.1
    have merge (z : ℂ) (h : ∀ i, part y 0 i = z*part x 0 i)
        (g : ∀ i, part y 1 i = z*part x 1 i) (i : Bits (n+1)) : y i = z*x i := by
      have H (j : Fin 2) : part y j (Fin.tail i) = z * part x j (Fin.tail i) := by
        fin_cases j
        · exact h _
        · exact g _
      simpa [part] using H (i 0)
    rcases hs.2.2 with h|h|⟨s,hs,t,ht,hd⟩
    · exact ⟨b,hb,merge b (fun i => by rw [hl i,h]; simp) hr⟩
    · exact ⟨a,ha,merge a hl (fun i => by rw [hr i,h]; simp)⟩
    · have eq := phase_unique_of_im_ne_zero hd (equation ha hb hl hr s (hm.2.2 s hs))
        (equation ha hb hl hr t (hm.2.2 t ht))
      have he : a*star a = 1 := by rw [star_def,mul_conj,ha,ofReal_one]
      have hab : a = b := calc
        a = a * 1 := by simp
        _ = b := by rw [eq, ← mul_assoc, he, one_mul]
      subst b
      exact ⟨a,ha,merge a hl hr⟩

end
end QatlibQuantumMeasurement.Papers.PereiraPure21
