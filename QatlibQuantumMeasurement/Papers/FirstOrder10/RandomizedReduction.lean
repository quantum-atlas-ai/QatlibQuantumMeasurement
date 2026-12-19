module

public import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
import Mathlib.Analysis.Matrix.Order

/-!
# Finite-trajectory reduction in Theorem 9

The derivative of a trajectory with only one varying copy has total
mass zero. Consequently the randomized, single-copy statistic can be
constructed from the conditional differences of Lemma 12 directly.
-/

namespace QatlibQuantumMeasurement.Papers.FirstOrder10

/-- The complete single-copy randomization on a finite adapted kernel.
No rank assumption enters this probabilistic reduction. -/
public theorem randomized_single_copy {R n m : ℕ} (hn : 0<n) {Ω : Type*}
    [Fintype Ω] [DecidableEq Ω] [Nonempty Ω]
    (K : Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (dK : Fin m → Fin R → (Fin R → Fin n → Ω) → Fin n → Ω → ℝ)
    (hK : IsSemiClassicalKernel K) (ha : ∀ i, IsAdaptedKernel (dK i))
    (hz : ∀ i r z κ, ∑ ω : Ω, dK i r z κ ω = 0)
    (T : (Fin R → Fin n → Ω) → Fin m → ℝ) (θ : Fin m → ℝ)
    (hl : IsLocallyUnbiased (fullTrajProb K) (fullTrajDeriv K dK) T θ) :
    let P := fullTrajProb K
    let q := fun x : Fin n × (Fin R → Fin n → Ω) => (1 / (n:ℝ)) * P x.2
    let dq := fun i (x : Fin n × (Fin R → Fin n → Ω)) =>
      (1 / (n:ℝ)) * fakeEnsembleDeriv K dK x.1 i x.2
    IsFiniteProbDist q ∧ ∃ S, IsLocallyUnbiased q dq S θ ∧
      ((n:ℝ) • estCov P T - estCov q S).PosSemidef := by
  intro P q dq
  have hd (κ : Fin n) (i : Fin m) : ∑ z, fakeEnsembleDeriv K dK κ i z = 0 := by
    unfold fakeEnsembleDeriv
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero fun r _ => by
      simpa only [mul_one] using sum_slotDerivWeight_mul_before_eq_zero hK ha hz i r κ
        (fun _ => 1) (fun _ _ _ => rfl)
  let F := fun (κ : Fin n) (z : Fin R → Fin n → Ω) (j : Fin m) =>
    ∑ r, martingaleDiff K T r κ z j
  obtain ⟨hp,_,hf,_,_,_,hc,hle,hb⟩ :=
    lemma12_semiclassical_martingale_reduction K dK hK ha hz T θ hl
  obtain ⟨hq,hu,hv⟩ := lemma13_single_copy_randomization hn (fun _ => P)
    (fakeEnsembleDeriv K dK) (fun _ => hp) hd F θ hf hb
  refine ⟨hq,_,hu,?_⟩
  rw [hv,← hc,← smul_sub]
  exact hle.smul (Nat.cast_nonneg n)

end QatlibQuantumMeasurement.Papers.FirstOrder10
