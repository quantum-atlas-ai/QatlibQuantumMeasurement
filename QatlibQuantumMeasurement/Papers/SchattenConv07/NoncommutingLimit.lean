module

public import QatlibQuantumMeasurement.Papers.SchattenConv07.CountableCorners

/-!
# Theorem 1 and its corollaries in countable spectral coordinates

One basis is fixed for the normal reference. All the approximants may
have arbitrary off-diagonal entries. In these coordinates the distance
is defined by the supremum of finite compressions, not by differences
of the individual eigenvalue lists.
-/

open Finset Filter Topology Matrix

namespace QatlibQuantumMeasurement.Papers.SchattenConv07

local notation "M" => Matrix ℕ ℕ ℂ

private theorem partialSum {m N : ℕ} (hm : N ≤ m) {R : Type} [AddCommMonoid R]
    (f : ℕ → R) :
    ∑ i : Fin m with i.val < N, f i.val = ∑ i ∈ Finset.range N, f i := by
  have e : (Finset.range m).filter (· < N) = Finset.range N := by
    ext i
    simp
    omega
  rw [Finset.sum_filter,Fin.sum_univ_eq_sum_range
    (fun i => if i < N then f i else 0),← Finset.sum_filter,e]

private theorem spectral_section {p : ℝ} (hp : 1 < p) (μ : ℕ → ℂ) (A : M)
    {m N : ℕ} (hm : N ≤ m) :
    (corner (diagonal μ - A) m).traceNorm ≤ 3 * (N : ℝ)^((p-1)/p) *
      schattenNorm (corner (diagonal μ - A) m) p + (corner A m).traceNorm +
        (∑ i ∈ Finset.range m, ‖μ i‖) - 2 * ∑ i ∈ Finset.range N, ‖μ i‖ := by
  let S := Finset.univ.filter (fun i : Fin m => i.val < N)
  have he : corner (diagonal μ - A) m = diagonal (fun i : Fin m => μ i) - corner A m := by
    ext i j
    simp [corner,diagonal_apply,Fin.val_inj]
  have hc : S.card = N := by simpa [S] using partialSum hm (fun _ => (1 : ℕ))
  have h := spectral_compression_estimate hp (1 : Matrix.unitaryGroup (Fin m) ℂ)
    (fun i => μ i.val) (corner A m) S
  have hs := Finset.sum_add_sum_compl S (fun i => ‖μ i.val‖)
  have hn : ∑ i ∈ S, ‖μ i.val‖ = ∑ i ∈ Finset.range N, ‖μ i‖ := partialSum hm (fun i => ‖μ i‖)
  have ha : ∑ i : Fin m, ‖μ i.val‖ = ∑ i ∈ Finset.range m, ‖μ i‖ :=
    Fin.sum_univ_eq_sum_range (fun i => ‖μ i‖) _
  simp only [OneMemClass.coe_one,Matrix.one_mul,conjTranspose_one,Matrix.mul_one,← he,hc] at h
  linarith

/-- Theorem 1, Eq. (1), for noncommuting countable matrices with the
finite-section norms. A unit trace norm for A implies the required bound
on every corner. The reference spectrum is absolutely summable. -/
public theorem countable_theorem1 {p : ℝ} (hp : 1 < p)
    {μ : ℕ → ℂ} (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    {A : M} (ha : ∀ m, (corner A m).traceNorm ≤ 1) (N : ℕ) :
    cornerNorm 1 (diagonal μ - A) ≤
      3 * (N : ℝ)^((p-1)/p) * cornerNorm p (diagonal μ - A) +
        2 * ∑' i, ‖μ (i+N)‖ := by
  have hbound : BddAbove (Set.range (fun m => schattenNorm (corner (diagonal μ - A) m) p)) := by
    refine ⟨2,?_⟩
    rintro _ ⟨m,rfl⟩
    exact (corner_bounded hp hs hμ ha m).1.trans (corner_bounded hp hs hμ ha m).2
  apply ciSup_le
  intro k
  rw [schattenNorm_one_eq_traceNorm]
  let m := max k N
  apply (corner_mono _ (show k ≤ m from le_max_left _ _)).trans
  have h := spectral_section hp μ A (show N ≤ m from le_max_right _ _)
  have hm := hs.sum_le_tsum (Finset.range m) (fun i _ => norm_nonneg _)
  have hn := hs.sum_add_tsum_nat_add N
  have hsup : schattenNorm (corner (diagonal μ - A) m) p ≤ cornerNorm p (diagonal μ - A) :=
    le_ciSup hbound m
  have hc := mul_le_mul_of_nonneg_left hsup (show 0 ≤ 3 * (N : ℝ)^((p-1)/p) by positivity)
  change (corner (diagonal μ - A) m).traceNorm ≤ _
  linarith [ha m]

/-- Corollary 1 with one common spectral basis and arbitrary noncommuting
approximants. The proof chooses the tail before sending the error to zero. -/
public theorem countable_corollary1 {p : ℝ} (hp : 1 < p)
    {μ : ℕ → ℂ} (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    {A : ℕ → M} (ha : ∀ n m, (corner (A n) m).traceNorm ≤ 1)
    (ht : Tendsto (fun n => cornerNorm p (diagonal μ - A n)) atTop (𝓝 0)) :
    Tendsto (fun n => cornerNorm 1 (diagonal μ - A n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  constructor
  · intro ε he
    exact Eventually.of_forall fun _ => lt_of_lt_of_le he
      (Real.sSup_nonneg (by rintro _ ⟨m,rfl⟩; exact schattenNorm_nonneg _ _))
  · intro ε he
    obtain ⟨N,hN⟩ := ((tendsto_sum_nat_add (fun i => ‖μ i‖)).eventually
      (gt_mem_nhds (show 0 < ε/4 by positivity))).exists
    have hm := (ht.const_mul (3 * (N : ℝ)^((p-1)/p)))
    rw [mul_zero] at hm
    filter_upwards [hm.eventually (gt_mem_nhds (half_pos he))] with n hn
    apply (countable_theorem1 hp hs hμ (ha n) N).trans_lt
    linarith

/-- Equation (4) with the same cutoff as the spectral examples. -/
public theorem countable_corollary2 {p : ℝ} (hp : 1 < p)
    {μ : ℕ → ℂ} (hs : Summable fun i => ‖μ i‖) (hμ : ∑' i, ‖μ i‖ = 1)
    {A : M} (ha : ∀ m, (corner A m).traceNorm ≤ 1)
    (he : 0 < cornerNorm p (diagonal μ - A)) :
    let ε := cornerNorm p (diagonal μ - A)
    cornerNorm 1 (diagonal μ - A) ≤
      (3 * (tailCutoff μ ε : ℝ)^((p-1)/p) + 2) * ε := by
  dsimp only
  have hc := countable_theorem1 hp hs hμ ha (tailCutoff μ (cornerNorm p (diagonal μ - A)))
  rw [add_mul]
  exact hc.trans (add_le_add_right (by gcongr; exact (tailCutoff_tail_lt μ he).le) _)

end QatlibQuantumMeasurement.Papers.SchattenConv07
