module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.OrbitDimensionAndPSI
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# One phase list with distinct ordered ratios

Differences of unequal powers of two have no repetitions: the larger
power is strictly above the difference and at most twice the difference.
Rescaling puts all the arguments inside the injectivity interval of sine.
-/

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

variable {d : ℕ}
open scoped Real

private noncomputable def angle (j : Fin d) : ℝ := (2:ℝ)^j.val / 2^d

private lemma positive (j : Fin d) : 0 < angle j := by unfold angle; positivity

private lemma gap {i j : Fin d} (h : i < j) : 2 * angle i ≤ angle j := by
  unfold angle
  rw [← mul_div_assoc, mul_comm (2:ℝ), ← pow_succ]
  exact div_le_div_of_nonneg_right
    (pow_le_pow_right₀ (by norm_num) (show i.val + 1 ≤ j.val from h)) (by positivity)

private lemma inc : StrictMono (angle (d := d)) :=
  fun i _ h => lt_of_lt_of_le (by linarith [positive i]) (gap h)

private lemma small (i j : Fin d) :
    angle i - angle j ∈ Set.Icc (-(π/2)) (π/2) := by
  have h (t : Fin d) : angle t ≤ 1 := by
    unfold angle
    exact (div_le_one (by positivity)).mpr
      (pow_le_pow_right₀ (by norm_num) t.isLt.le)
  constructor <;> linarith [Real.two_le_pi, positive i, positive j, h i, h j]

private lemma positive_difference {i j k l : Fin d} (hij : j < i)
    (h : angle i - angle j = angle k - angle l) : i = k ∧ j = l := by
  have hkl : l < k := inc.lt_iff_lt.mp (by linarith [inc hij])
  have he : i = k := by
    rcases lt_trichotomy i k with hik | hik | hik
    · linarith [gap hik, gap hkl, positive j]
    · exact hik
    · linarith [gap hik, gap hij, positive l]
  subst k
  exact ⟨rfl, inc.injective (by linarith)⟩

private lemma ratios {i j k l : Fin d} (hij : i ≠ j)
    (h : eigenRatio angle (i,j) = eigenRatio angle (k,l)) : i = k ∧ j = l := by
  have he : angle i - angle j = angle k - angle l := by
    apply Real.injOn_sin (small i j) (small k l)
    simpa [eigenRatio, freqRatio] using congrArg Complex.im h
  rcases lt_or_gt_of_ne hij with h | h
  · exact (positive_difference (k := l) (l := k) h (by linarith)).symm
  exact positive_difference h he

/-- Nonemptiness of the frequency condition in (11), with phases
understood modulo 2π. -/
public theorem exists_separated_phases (d : ℕ) :
    ∃ φ : Fin d → ℝ, (∀ k j, k ≠ j → eigenRatio φ (j,k) ≠ 1) ∧
      ∀ p q : offDiagIndex d,
        eigenRatio φ (p.1.2,p.1.1) = eigenRatio φ (q.1.2,q.1.1) → p = q := by
  refine ⟨angle, ?_, ?_⟩
  · intro k j hkj he
    have h : eigenRatio angle (k,k) = 1 := by
      apply Complex.ext <;> simp [eigenRatio, freqRatio]
    exact hkj.symm (ratios hkj.symm (he.trans h.symm)).1
  intro p q he
  obtain ⟨h2,h1⟩ := ratios p.2.symm he
  exact Subtype.ext (Prod.ext h1 h2)

end QatlibQuantumMeasurement.Papers.RandUnitary09
