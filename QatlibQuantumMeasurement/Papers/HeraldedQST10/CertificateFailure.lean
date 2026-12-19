module

public import QatlibQuantumMeasurement.Papers.HeraldedQST10.LocalProjectors
public import QatlibQuantumMeasurement.Papers.HeraldedQST10.HeraldedMPS

/-!
# Exact data and zero estimated error without vector identification

The local tests commute, so the non-unit overlap eigenvalues are zero.
For the orthogonal input the measured local energies and estimation
errors all vanish. Only a ground-space conclusion can follow.
-/

namespace QatlibQuantumMeasurement.Papers.HeraldedQST10.EndBond

local notation "W" => (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → (Fin 2 × Fin 2) → ℂ

private theorem sandwich (f : W) : first (second (first f)) = second (first f) := by
  rw [(local_tests.1 (first f)).2.2,(local_tests.1 f).1]

private theorem scale (z : ℂ) (f : W) :
    first (z • f) = z • first f ∧ second (z • f) = z • second f := by
  constructor <;> funext a b c <;>
    simp only [first,second,Pi.smul_apply,smul_eq_mul,mul_sub,Finset.mul_sum] <;>
    simp only [mul_left_comm]

/-- All non-unit eigenvalues of the sandwich vanish. In particular the
γ=0 test has a strictly positive gap lower bound. -/
public theorem overlap_zero (f : W) (hf : f ≠ 0)
    (z : ℂ) (hz : first (second (first f)) = z • f) (hne : z ≠ 1) : z = 0 := by
  rw [sandwich] at hz
  have h : second (first (second (first f))) = second (first f) := by
    rw [sandwich,(local_tests.1 (first f)).2.1]
  rw [hz,(scale z f).1,(scale z _).2,hz,smul_smul] at h
  have hs : (z*z-z) • f = 0 := by rw [sub_smul,h,sub_self]
  have e := (smul_eq_zero.mp hs).resolve_right hf
  rw [← mul_sub_one] at e
  exact (mul_eq_zero.mp e).resolve_right (sub_ne_zero.mpr hne)

/-- The zero-error, zero-overlap-parameter bound for the candidate
vector fails even with exact agreement on the two measured blocks. -/
public theorem certificate_failure :
    let τ := hmps_tau (n := 2) 0 (fun _ => 0) (fun _ => 0)
    (first closed = 0 ∧ second closed = 0) ∧
    (first changed = 0 ∧ second changed = 0) ∧
    Complex.normSq (∑ a, ∑ b, ∑ c, changed a b c * star (closed a b c)) < 1-τ := by
  obtain ⟨_,h₁,h₂,h₃,h₄⟩ := local_tests
  exact ⟨⟨h₁,h₂⟩,⟨h₃,h₄⟩,by rw [orthogonal_pair.2.2]; simp [hmps_tau]⟩

end QatlibQuantumMeasurement.Papers.HeraldedQST10.EndBond
