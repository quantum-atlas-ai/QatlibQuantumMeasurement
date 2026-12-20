module

public import QatlibQuantumMeasurement.Papers.PereiraPure21.Merges

/-! ## Local and controlled readout in (16)–(17)

The rightmost qubit is read first, as in (22)–(24). The controls
in Fig. 1 test the already rotated qubits. A local setting instead
applies the analyzer unconditionally to the last k qubits.
-/

@[expose] public section
open Complex Matrix
open QatlibQuantumMeasurement.Papers.VerdeilPure22

namespace QatlibQuantumMeasurement.Papers.PereiraPure21
noncomputable section

/-- The two rows used for the basis rotation are orthonormal. -/
theorem analyzer_unitary (s : Setting) :
    let U : Matrix (Fin 2) (Fin 2) ℂ := of (analyzer s)
    U * Uᴴ = 1 := by
  intro U
  have h : star (phase s.angle) * phase s.angle = 1 := by
    rw [star_def, ← normSq_eq_conj_mul_self]
    simp [phase, normSq_eq_norm_sq, norm_exp_ofReal_mul_I]
  have e : (s.u:ℂ)^2 + (s.v:ℂ)^2 = 1 := by exact_mod_cast s.unit
  rw [star_def] at h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [U, mul_apply, Fin.sum_univ_two, analyzer]
  · linear_combination e + (s.v:ℂ)^2 * h
  · linear_combination -(s.u:ℂ) * (s.v:ℂ) * h
  · linear_combination -(s.u:ℂ) * (s.v:ℂ) * h
  · linear_combination e + (s.u:ℂ)^2 * h

/-- None implements the controlled circuit. A suffix length implements a
local circuit. The unchanged row is the computational bra. -/
def useGate {n : ℕ} (k : Option ℕ) (w : Bits n) : Prop :=
  match k with
  | none => w = fun _ => 1
  | some j => n+1 ≤ j

open Classical in
def circuit (s : Setting) (k : Option ℕ) :
    (n : ℕ) → (Bits n → ℂ) → Bits n → ℂ
  | 0, x, w => x w
  | n+1, x, w =>
    let below := fun a => circuit s k n (part x a) (Fin.tail w)
    if useGate k (Fin.tail w) then
      analyzer s (w 0) 0 * below 0 + analyzer s (w 0) 1 * below 1
    else below (w 0)

variable {n : ℕ}

private theorem suffix (s : Setting) (k : Option ℕ) (x : Bits n → ℂ)
    (h : ∀ j, k = some j → n ≤ j) :
    circuit s k n x (fun _ => 1) = row (analyzer s 1) x := by
  induction n with
  | zero =>
    simp [circuit, VerdeilPure22.row]
    exact congrArg x (Subsingleton.elim _ _)
  | succ n ih =>
    have hg : useGate k (fun _ : Fin n => 1) := by
      cases k with
      | none => rfl
      | some j => exact h j rfl
    have ht : ∀ j, k = some j → n ≤ j := fun j hj => Nat.le_of_succ_le (h j hj)
    rw [circuit, row_split]
    dsimp only
    split
    case isFalse h => exact False.elim (h hg)
    exact congrArg₂ (· + ·) (congrArg (_ * ·) (ih _ ht)) (congrArg (_ * ·) (ih _ ht))

/-- The first zero encountered from the right is the plus outcome. -/
theorem read_plus (s : Setting) (k : Option ℕ) (x : Bits (n+1) → ℂ)
    (h : ∀ j, k = some j → n+1 ≤ j) :
    normSq (circuit s k (n+1) x (Fin.cons 0 (fun _ => 1))) = born s x := by
  have hg : useGate k (fun _ : Fin n => 1) := by
    cases k with
    | none => rfl
    | some j => exact h j rfl
  have ht : ∀ j, k = some j → n ≤ j := fun j hj => Nat.le_of_succ_le (h j hj)
  rw [circuit]
  dsimp only
  split
  case isFalse h => exact False.elim (h hg)
  simp only [Fin.tail_cons, Fin.cons_zero, suffix s k _ ht]
  rfl

/-- Matching data from the controlled basis, or from all suffix lengths. -/
def agrees (localOnly : Bool) (S : Set Setting) (x y : Bits n → ℂ) : Prop :=
  ∀ s ∈ S, ∀ k : Option ℕ, (if localOnly then ∃ j, k = some j ∧ 1 ≤ j ∧ j ≤ n else k = none) →
    ∀ w, w ≠ (fun _ => 1) →
      normSq (circuit s k n x w) = normSq (circuit s k n y w)

/-- The two families supply all (4) probabilities at every prefix. -/
theorem readout_complete (localOnly : Bool) (S : Set Setting) {x y : Bits n → ℂ}
    (hz : ∀ i, normSq (x i) = normSq (y i)) (hm : agrees localOnly S x y) :
    matched S n x y := by
  induction n with
  | zero => exact hz _
  | succ n ih =>
    have sub (b : Fin 2) : matched S n (part x b) (part y b) := by
      refine ih (fun _ => hz _) ?_
      intro s hs k hk w hw
      have hg : ¬ useGate k w := by
        split at hk
        · obtain ⟨j,rfl,_,hj⟩ := hk
          exact Nat.not_succ_le_self n ∘ (fun h => Nat.le_trans h hj)
        · subst k
          exact hw
      have hn : Fin.cons b w ≠ (fun _ => (1 : Fin 2)) := by
        intro he
        apply hw
        funext i
        simpa only [Fin.cons_succ] using congrFun he i.succ
      have he := hm s hs k (by
        split
        · rw [ite_eq_left (by assumption)] at hk
          obtain ⟨j,rfl,hj,hk⟩ := hk
          exact ⟨j,rfl,hj,hk.trans (Nat.le_succ n)⟩
        · rwa [ite_eq_right (by assumption)] at hk) _ hn
      rw [circuit,circuit] at he
      dsimp only at he
      split at he
      case isTrue h => exact False.elim (hg h)
      simpa only [Fin.tail_cons, Fin.cons_zero] using he
    refine ⟨sub 0, sub 1, ?_⟩
    intro s hs
    let m : Option ℕ := if localOnly then some (n+1) else none
    have hn : (Fin.cons 0 (fun _ : Fin n => (1:Fin 2)) : Bits (n+1)) ≠ fun _ => 1 := by
      intro he
      simpa using congrFun he 0
    have he := hm s hs m (by cases localOnly <;> simp [m]) _ hn
    have hk : ∀ j, m = some j → n+1 ≤ j := by cases localOnly <;> simp [m]
    rw [read_plus _ _ _ hk,read_plus _ _ _ hk] at he
    exact he

/-- Family sizes, including the shared computational basis. -/
theorem setting_counts (m n : ℕ) :
    Fintype.card (Unit ⊕ (Fin m × Fin n)) = m*n + 1 ∧
    Fintype.card (Unit ⊕ Fin m) = m + 1 := by simp [add_comm]

end
end QatlibQuantumMeasurement.Papers.PereiraPure21
