module

public import QatlibQuantumMeasurement.Papers.PauliLowRank11.RecoveryAndNNQ

/-!
# Repeated settings and the quotient property in (60)

In the iid model from Section 2 a repeated observable forces two output
coordinates to agree. Consequently the image of the entire matrix
space misses points arbitrarily close to the origin.
-/

namespace QatlibQuantumMeasurement.Papers.PauliLowRank11

/-- The distinctness hypothesis cannot be dropped in the quotient
argument for sampling with replacement. -/
public theorem repeated_setting {d m : ℕ} (S : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (i j : Fin m) (hij : i ≠ j) (hs : S i = S j) (r : ℝ) (hr : 0 < r) :
    ∃ y : Fin m → ℂ, (∑ k, ‖y k‖ ^ 2) ≤ r^2 ∧
      ∀ X, scaledSamplingOp d S X ≠ y := by
  refine ⟨fun k => if k=i then (r:ℂ) else 0,?_,?_⟩
  · rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk; simp [hk]
    · simp
  · intro X he
    have hh := congrFun he i
    have ht := congrFun he j
    simp only [scaledSamplingOp,hs,ite_true] at hh
    simp only [scaledSamplingOp,ite_eq_right hij.symm] at ht
    have hv := hh.symm.trans ht
    exact (by exact_mod_cast hr.ne' : (r:ℂ) ≠ 0) hv

end QatlibQuantumMeasurement.Papers.PauliLowRank11
