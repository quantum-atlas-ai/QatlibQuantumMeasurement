module

public import QatlibQuantumMeasurement.Papers.FourDMin3P19.Polarization
public import QatlibQuantumMeasurement.Papers.MinPureQudit17.PureQuditTomography
import Mathlib.Tactic.FinCases

@[expose] public section

/-!
# The two different reference choices of arXiv:1707.03306v1

In the adaptive scheme the reference is one of the d encoded slits.
The fixed scheme supplies an additional coherent slit of known
nonzero intensity. Its reading is not one of the d encoded populations.
-/

open Matrix Complex QatlibQuantumMeasurement.Concepts.Coherence
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.MinPureQudit17

namespace PSI

open QatlibQuantumMeasurement.Papers.FourDMin3P19

noncomputable section

def phase : Fin 3 → ℂ := ![phaseOne,phaseTwo,phaseThree]

private theorem phase_cases (z : ℂ) (hz : z ∈ ({phaseOne,phaseTwo,phaseThree} : Set ℂ)) :
    ∃ i, phase i = z := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz
  rcases hz with rfl | rfl | rfl
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩
  · exact ⟨2,rfl⟩

variable {d : ℕ}

/-- Eq. (6) as a complex equality from the actual rank-one readouts. -/
theorem born_differences {ι : Type*} [Fintype ι] [DecidableEq ι] (x : ι → ℂ)
    (r j : ι) :
    let p : Fin 3 → ℂ := fun i => readout (vecMulVec x (star x)) r j (phase i)
    (p 0 - p 1) + I * (p 2 - p 1) = (Real.sqrt 2:ℂ) * x r * star (x j) := by
  intro p
  rw [mul_assoc]
  exact three_projectors (vecMulVec x (star x)) r j

/-- The adaptive list has d populations and three settings over the
remaining d−1 slits. -/
abbrev AdaptiveIndex (r : Fin d) := Fin d ⊕ Fin 3 × {j : Fin d // j ≠ r}

def adaptiveData (A : Matrix (Fin d) (Fin d) ℂ) (r : Fin d) : AdaptiveIndex r → ℂ
  | .inl j => A j j
  | .inr (l,j) => readout A r j.val (phase l)

/-- A largest population can always be chosen. Its adaptive record
identifies the pure input even against positive mixed alternatives. -/
theorem adaptive_slits [NeZero d] (A : Matrix (Fin d) (Fin d) ℂ)
    (ha : A.PosSemidef) (ht : A.trace = 1) (hp : Pure A) :
    ∃ r : Fin d, (∀ i, (A i i).re ≤ (A r r).re) ∧
      Fintype.card (AdaptiveIndex r) = 4*d-3 ∧
      ∀ B : Matrix (Fin d) (Fin d) ℂ, B.PosSemidef → adaptiveData A r = adaptiveData B r → A = B := by
  obtain ⟨r,hmax,_,he⟩ := adaptive_reconstruction ha ht hp
  refine ⟨r,hmax,?_,?_⟩
  · simp [AdaptiveIndex, Fintype.card_subtype_compl]
    omega
  · intro B hb h
    refine he B hb (fun i => congrFun h (.inl i)) ?_
    intro j hj z hz
    obtain ⟨l,rfl⟩ := phase_cases z hz
    exact congrFun h (.inr (l,⟨j,hj⟩))

/-- The first exposure gives the d encoded populations. The other
three exposures use the extra slit, indexed by none. -/
def snapshots (A : Matrix (Option (Fin d)) (Option (Fin d)) ℂ) :
    Fin 4 → Fin d → ℂ := fun i j =>
  ![A (some j) (some j),readout A none (some j) phaseOne,
    readout A none (some j) phaseTwo,readout A none (some j) phaseThree] i

/-- Four exposures suffice with a calibrated reference. Every trial
covers all target slits at once. -/
theorem calibrated_snapshots (A B : Matrix (Option (Fin d)) (Option (Fin d)) ℂ)
    (ha : A.PosSemidef) (hb : B.PosSemidef) (hp : Pure A)
    (hr : A none none ≠ 0) (he : A none none = B none none)
    (h : snapshots A = snapshots B) :
    A = B ∧ Fintype.card (Fin 4 × Fin d) = 4*d := by
  have hdiag (i : Option (Fin d)) : A i i = B i i := by
    cases i with
    | none => exact he
    | some j => exact congrFun (congrFun h 0) j
  have hph (i : Option (Fin d)) (hi : i ≠ none) :
      ∀ z ∈ ({phaseOne,phaseTwo,phaseThree} : Set ℂ),
      readout A none i z = readout B none i z := by
    cases i with
    | none => exact (hi rfl).elim
    | some j =>
      intro z hz
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hz
      rcases hz with rfl | rfl | rfl
      · exact congrFun (congrFun h 1) j
      · exact congrFun (congrFun h 2) j
      · exact congrFun (congrFun h 3) j
  have hpb : Pure B := by
    apply (purity_from_settings hb (show B none none ≠ 0 by rwa [← he])).mpr
    intro j hj
    dsimp only
    rw [← hph j hj phaseOne (by simp),← hph j hj phaseTwo (by simp),
      ← hph j hj phaseThree (by simp),← he, ← hdiag]
    exact (purity_from_settings ha hr).mp hp j hj
  exact ⟨(fixed_reference ha hb hp hpb hr he hph).1,by simp⟩

end
end PSI
end QatlibQuantumMeasurement.Papers.MinPureQudit17
