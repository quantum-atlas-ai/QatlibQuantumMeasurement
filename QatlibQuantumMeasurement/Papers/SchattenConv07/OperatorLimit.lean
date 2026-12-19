module

public import QatlibQuantumMeasurement.Papers.SchattenConv07.HilbertSections

/-!
# Operator form of Eq. (1) and the two corollaries

We use the spectral representation of the normal reference supplied in
Theorem 1. Each norm bound here quantifies over every finite orthonormal
family in H. The approximation is a bounded linear operator, without
commutation, normality or positivity assumptions.
-/

open Matrix Filter Topology
open scoped InnerProductSpace

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A₀ A : H →L[ℂ] H} {μ : ℕ → ℂ} {p : ℝ}

private theorem spectral_difference (b : HilbertBasis ℕ ℂ H)
    (he : ∀ i, A₀ (b i) = μ i • b i) (A : H →L[ℂ] H) :
    block (A₀ - A) b = diagonal μ - block A b := by
  ext i j
  simp only [block,of_apply,_root_.sub_apply,inner_sub_right,he,
    inner_smul_right,orthonormal_iff_ite.mp b.orthonormal,Matrix.sub_apply,diagonal_apply]
  by_cases h : i = j
  · subst i; simp
  · simp [h]

private theorem bound_sections (b : HilbertBasis ℕ ℂ H)
    (ha : SchattenBound 1 A 1) (m : ℕ) : (corner (block A b) m).traceNorm ≤ 1 := by
  rw [← schattenNorm_one_eq_traceNorm]
  exact ha m _ (b.orthonormal.comp Fin.val Fin.val_injective)

private theorem bound_lift (hp : 1 < p)
    (b : HilbertBasis ℕ ℂ H) (he : ∀ i, A₀ (b i) = μ i • b i)
    (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    (ha : SchattenBound 1 A 1) {c : ℝ}
    (h : cornerNorm 1 (diagonal μ - block A b) ≤ c) :
    SchattenBound 1 (A₀ - A) c := by
  apply basis_trace_bound b
  intro m
  rw [spectral_difference b he,← schattenNorm_one_eq_traceNorm]
  refine le_trans (le_ciSup (f := fun n => schattenNorm (corner (diagonal μ - block A b) n) 1) ?_ m) h
  refine ⟨2,?_⟩
  rintro _ ⟨n,rfl⟩
  dsimp only
  rw [schattenNorm_one_eq_traceNorm]
  exact (corner_bounded hp hs hμ (bound_sections b ha) n).2

/-- Theorem 1 for operators in the finite-compression definition of a
Schatten bound. Taking any valid p-norm upper bound ε gives the stated
trace bound with coefficients 3 and 2. -/
public theorem operator_theorem1 (hp : 1 < p)
    (b : HilbertBasis ℕ ℂ H) (he : ∀ i, A₀ (b i) = μ i • b i)
    (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    (ha : SchattenBound 1 A 1) {ε : ℝ} (hε : SchattenBound p (A₀ - A) ε) (N : ℕ) :
    SchattenBound 1 (A₀ - A) (3 * (N : ℝ)^((p-1)/p) * ε + 2 * ∑' i, ‖μ (i+N)‖) := by
  apply bound_lift hp b he hs hμ ha
  have hb : cornerNorm p (diagonal μ - block A b) ≤ ε := by
    rw [← spectral_difference b he]
    apply ciSup_le
    intro m
    exact hε m _ (b.orthonormal.comp Fin.val Fin.val_injective)
  apply (countable_theorem1 hp hs hμ (bound_sections b ha) N).trans
  gcongr

/-- Corollary 1. For every tolerance, every finite compression satisfies
the trace bound with that tolerance for all sufficiently large indices. -/
public theorem operator_corollary1 (hp : 1 < p)
    (b : HilbertBasis ℕ ℂ H) (he : ∀ i, A₀ (b i) = μ i • b i)
    (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    (T : ℕ → H →L[ℂ] H) (ha : ∀ n, SchattenBound 1 (T n) 1)
    (ht : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, SchattenBound p (A₀ - T n) ε) :
    ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, SchattenBound 1 (A₀ - T n) δ := by
  intro δ hδ
  obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (fun i => ‖μ i‖)).eventually
    (gt_mem_nhds (show 0 < δ/4 by positivity))).exists
  let C := 3 * (N : ℝ)^((p-1)/p)
  have hc : 0 ≤ C := by unfold C; positivity
  have hd : 0 < δ / (2*(C+1)) := by positivity
  filter_upwards [ht _ hd] with n hn
  intro k v hv
  refine (operator_theorem1 hp b he hs hμ (ha n) hn N k v hv).trans ?_
  have hle : C * (δ / (2*(C+1))) ≤ δ/2 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  change C * _ + _ ≤ _
  linarith

/-- Corollary 2 at a positive tolerance, using the spectral cutoff of
the paper. -/
public theorem operator_corollary2 (hp : 1 < p)
    (b : HilbertBasis ℕ ℂ H) (he : ∀ i, A₀ (b i) = μ i • b i)
    (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    (ha : SchattenBound 1 A 1) {ε : ℝ} (ht : 0 < ε)
    (hε : SchattenBound p (A₀ - A) ε) :
    SchattenBound 1 (A₀ - A) ((3 * (tailCutoff μ ε : ℝ)^((p-1)/p) + 2) * ε) := by
  intro k v hv
  refine (operator_theorem1 hp b he hs hμ ha hε (tailCutoff μ ε) k v hv).trans ?_
  rw [add_mul]
  linarith [tailCutoff_tail_lt μ ht]

end QatlibQuantumMeasurement.Papers.SchattenConv07
