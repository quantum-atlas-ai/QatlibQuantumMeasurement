module

public import QatlibQuantumMeasurement.Papers.GHZUnique25.RankReduction
import Mathlib.Tactic.FinCases

/-!
# Qutrits and the missing Gell-Mann expectation

The two cases of Theorem 2 are kept separate. The second clause has
different indices in the statement and in the proof. Competitors may
have complex amplitudes even for a real target.
-/

open Complex
namespace QatlibQuantumMeasurement.Papers.GHZUnique25.Qutrit
noncomputable section
local notation "V" => Fin 3 → ℂ

@[expose] public def unit (x : V) : Prop :=
  normSq (x 0) + normSq (x 1) + normSq (x 2) = 1

/-- Equalities in (A3). Each consecutive complex entry represents its
two real observations. The real 02 component is absent in A₆. -/
@[expose] public def agree (seven : Bool) (x y : V) : Prop :=
  pureProjector x 1 0 = pureProjector y 1 0 ∧
  normSq (x 0)-normSq (x 1) = normSq (y 0)-normSq (y 1) ∧
  pureProjector x 2 1 = pureProjector y 2 1 ∧
  (pureProjector x 2 0).im = (pureProjector y 2 0).im ∧
  (seven = true → (pureProjector x 2 0).re = (pureProjector y 2 0).re)

@[expose] public def udp (seven : Bool) (x : V) : Prop :=
  ∀ y, unit y → agree seven x y → pureProjector x = pureProjector y

private lemma squares {s : Bool} {x y : V} (hx : unit x) (hy : unit y) (he : agree s x y) :
    ∀ i, normSq (x i) = normSq (y i) := by
  have h := congrArg normSq he.1
  simp [pureProjector] at h
  have hd := he.2.1
  have h0 : normSq (x 0)+normSq (x 1) = normSq (y 0)+normSq (y 1) := by
    have hq : (normSq (x 0)+normSq (x 1))^2 = (normSq (y 0)+normSq (y 1))^2 := by
      nlinarith [congrArg (fun a : ℝ => a^2) hd]
    nlinarith [normSq_nonneg (x 0),normSq_nonneg (x 1),normSq_nonneg (y 0),normSq_nonneg (y 1)]
  unfold unit at hx hy
  intro i;fin_cases i <;> simp only [Fin.zero_eta,Fin.mk_one,Fin.reduceFinMk] <;> linarith

private lemma complete {s : Bool} {x y : V} (hx : unit x) (hy : unit y) (h : agree s x y)
    (h20 : pureProjector x 2 0 = pureProjector y 2 0) : pureProjector x = pureProjector y := by
  have hd (i : Fin 3) : pureProjector x i i = pureProjector y i i := by
    simp [pureProjector,mul_conj,squares hx hy h]
  have rev (i j : Fin 3) (h : pureProjector x i j = pureProjector y i j) :
      pureProjector x j i = pureProjector y j i := by
    rw [← (pureProjector_isHermitian x).apply,← (pureProjector_isHermitian y).apply,h]
  ext i j;fin_cases i <;> fin_cases j <;> first
  | exact hd _
  | exact h.1
  | exact h.2.2.1
  | exact h20
  | exact rev _ _ h.1
  | exact rev _ _ h.2.2.1
  | exact rev _ _ h20

/-- The positive A₇ assertion in Theorem 2. -/
public theorem seven_unique {x : V} (hx : unit x) : udp true x := by
  intro y hy h
  exact complete hx hy h (Complex.ext (h.2.2.2.2 rfl) h.2.2.2.1)

private lemma link (x : V) :
    pureProjector x 2 1 * pureProjector x 1 0 =
      pureProjector x 2 0 * (normSq (x 1) : ℂ) := by
  unfold pureProjector
  rw [← mul_conj,star_def]
  ring

/-- The A₆ criterion in the proof of Theorem 2 and §IV A. -/
public theorem six_criterion (a : Fin 3 → ℝ) (hu : unit (fun i => ↑(a i))) :
    ¬udp false (fun i => ↑(a i)) ↔ a 1=0 ∧ a 0≠0 ∧ a 2≠0 := by
  let x : V := fun i => ↑(a i)
  constructor
  · intro hn
    by_contra h
    apply hn
    intro y hy he
    change agree false x y at he
    apply complete hu hy he
    have hs := squares hu hy he
    by_cases h1 : a 1 = 0
    · have hz (i : Fin 3) (h : a i=0) : y i = 0 :=
        normSq_eq_zero.mp ((hs i).symm.trans (by simp [h]))
      have hh : a 0=0 ∨ a 2=0 := by tauto
      rcases hh with hw|hw
      · simp [pureProjector,hw,hz _ hw]
      · simp [pureProjector,hw,hz _ hw]
    · have hne : (normSq (x 1):ℂ) ≠ 0 := by simp [x,h1]
      apply mul_right_cancel₀ hne
      rw [← link,he.1,he.2.2.1,link,hs]
  · rintro ⟨h1,h0,h2⟩ h
    let y : V := ![↑(a 0),0,-↑(a 2)]
    have hy : unit y := by simpa [unit,y,h1] using hu
    have he : agree false x y := by simp [agree,x,y,pureProjector,h1]
    have hr := congrArg (fun A => A 2 0) (h y hy he)
    simp [pureProjector,y] at hr
    have ht : a 2 * a 0 = -(a 2 * a 0) := by exact_mod_cast hr
    exact (mul_ne_zero h2 h0) (by linarith)

/-- A real normalized qutrit violates the printed A₆ biconditional. -/
public theorem printed_six_fails :
    ∃ a : Fin 3 → ℝ, unit (fun i => ↑(a i)) ∧ a 0=0 ∧ a 1≠0 ∧ a 2≠0 ∧
      udp false (fun i => ↑(a i)) := by
  let a : Fin 3 → ℝ := ![0,3/5,4/5]
  have hu : unit (fun i => ↑(a i)) := by norm_num [unit,a,normSq_ofReal]
  exact ⟨a,hu,rfl,by norm_num [a],by norm_num [a],
    by_contradiction fun hn => (by norm_num [a] : a 1 ≠ 0) ((six_criterion a hu).mp hn).1⟩
end
end QatlibQuantumMeasurement.Papers.GHZUnique25.Qutrit
