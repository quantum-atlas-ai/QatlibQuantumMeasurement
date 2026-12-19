module

public import QatlibQuantumMeasurement.Papers.IncompLowRank15.PauliSettingKernel
public import Mathlib.Data.Fintype.BigOperators

@[expose] public section

/-!
# Selecting the Pauli settings without an oracle

A two-channel diagonal MPO can hide a full-weight Pauli word. Follow
any deterministic adaptive protocol on the uniform outcome history.
If it visits fewer than 3^n settings, both signs of a missing word
have that same history, even with exact probabilities.
-/

namespace QatlibQuantumMeasurement.Papers.TTCrossQST22

open IncompLowRank15
open Qatlib.Concepts.ChannelTheory.Stinespring (pauliMatrix)
open scoped ComplexOrder

variable {n : ℕ}
local notation "M" => Matrix (Basis n) (Basis n) ℂ

/-- Diagonal bond matrices, with the boundary coefficient c. The
same binary label is propagated along every bond. -/
def TwoChannels (ρ : M) : Prop :=
  ∃ (c : Bool → ℂ) (A : Bool → Fin n → Matrix (Fin 2) (Fin 2) ℂ),
    ρ = ∑ b, c b • tensorMatrix (A b)

private theorem small (s : Setting n) (b : Bool) : TwoChannels (witness s b) := by
  have ht : tensorMatrix (fun _ : Fin n => 1) = (1:M) := by
    ext x y
    simp only [tensorMatrix, Matrix.of_apply, Matrix.one_apply]
    by_cases h : x = y
    · subst y; simp
    obtain ⟨j,hj⟩ : ∃ j, x j ≠ y j := by simpa [funext_iff] using h
    rw [ite_eq_right h]
    exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)
  refine ⟨fun a => ((dimension n)⁻¹:ℝ) • (if a then (sign b:ℂ) else 1),
    fun a => if a then (fun i => pauliMatrix (s i)) else (fun _ => 1),?_⟩
  simp only [Fintype.sum_bool,ite_true,Bool.false_eq_true,ite_false,ht,witness,pauliWord]
  ext x y
  simp [Complex.real_smul,mul_assoc,add_comm]

abbrev History (n : ℕ) := List (Setting n × (Outcome n → ℝ))

def history (choose : History n → Setting n) (law : Setting n → Outcome n → ℝ) :
    ℕ → History n
  | 0 => []
  | m+1 =>
    let h := history choose law m
    (choose h,law (choose h)) :: h

private theorem same_history (choose : History n → Setting n)
    (uniform : Setting n → Outcome n → ℝ) (m : ℕ) (s : Setting n)
    (h : s ∉ (history choose uniform m).map Prod.fst) (law : Setting n → Outcome n → ℝ)
    (hl : ∀ t, s ≠ t → law t = uniform t) :
    history choose law m = history choose uniform m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [history,List.map_cons,List.mem_cons,not_or] at h
    rw [history,ih h.2,hl _ h.1]
    rfl

/-- Even a history-dependent choice of local Pauli settings cannot
identify every unknown two-channel MPO below the full setting count. -/
theorem bond_two_indistinguishable (hn : 0 < n) (choose : History n → Setting n)
    (m : ℕ) (hm : m < 3^n) :
    ∃ ρ σ : M, TwoChannels ρ ∧ TwoChannels σ ∧ ρ.PosSemidef ∧ σ.PosSemidef ∧
      ρ.trace = 1 ∧ σ.trace = 1 ∧ ρ ≠ σ ∧
      history choose (born ρ) m = history choose (born σ) m := by
  let uniform := fun (_ : Setting n) (_ : Outcome n) => 1 / dimension n
  let keys := (history choose uniform m).map Prod.fst
  have hlen : keys.length = m := by
    dsimp only [keys]
    rw [List.length_map]
    clear hm
    induction m with
    | zero => rfl
    | succ k ih => simp only [history,List.length_cons,ih]
  obtain ⟨s,hs⟩ : ∃ s : Setting n, s ∉ keys := by
    by_contra! h
    have he : keys.toFinset = Finset.univ :=
      Finset.eq_univ_of_forall (fun s => List.mem_toFinset.mpr (h s))
    have hc := List.toFinset_card_le keys
    rw [he,Finset.card_univ,hlen] at hc
    exact hm.not_ge (by simpa [Setting] using hc)
  have he (b : Bool) : history choose (born (witness s b)) m = history choose uniform m := by
    apply same_history choose uniform m s hs
    intro t ht
    funext o
    simp [witness_born,ht,uniform]
  refine ⟨witness s true,witness s false,small _ _,small _ _,witness_posSemidef _ _,
    witness_posSemidef _ _,witness_trace hn _ _,witness_trace hn _ _,?_,(he _).trans (he _).symm⟩
  intro h
  have hh := congrArg (fun ρ => born ρ s (fun _ => true)) h
  rw [witness_born,witness_born] at hh
  have hd : 0 < dimension n := by rw [dimension_eq_pow]; positivity
  have hbad : (2:ℝ)/dimension n = 0 := by norm_num [sign] at hh ⊢;exact hh
  exact (div_pos (by norm_num) hd).ne' hbad

end QatlibQuantumMeasurement.Papers.TTCrossQST22
