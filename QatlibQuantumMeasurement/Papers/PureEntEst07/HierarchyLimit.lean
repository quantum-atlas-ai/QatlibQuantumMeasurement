module

public import QatlibQuantumMeasurement.Papers.PureEntEst07.PureEntanglementEst
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith

/-! ## From completeness of PPT extensions to the limit of their optima

The DPS characterization is the external input [8,13]. The optimizing
operators may change at every level. Intersect their compact upper
level sets in the original strategy space, after partial trace.
-/

open Filter
namespace QatlibQuantumMeasurement.Papers.PureEntEst07

/-- Propositions 1 and 2. Compactness is needed to exchange the
decreasing intersection with the optimization in (7) and (11). -/
public theorem hierarchy_limit {S : Type*} [TopologicalSpace S] [T2Space S]
    {E : ℕ → Type*} [∀ n, TopologicalSpace (E n)]
    (K : ∀ n, Set (E n)) (reduce : ∀ n, E n → S)
    (hc : ∀ n, IsCompact (K n)) (hr : ∀ n, Continuous (reduce n))
    (hstep : ∀ n, reduce (n+1) '' K (n+1) ⊆ reduce n '' K n)
    (sep : Set S) (hDPS : sep = ⋂ n, reduce n '' K n)
    (fid : S → ℝ) (hf : Continuous fid) (F : ℝ) (Fn : ℕ → ℝ)
    (hs : IsOptimalFidelity fid sep F)
    (hn : ∀ n, IsOptimalFidelity fid (reduce n '' K n) (Fn n)) :
    Antitone Fn ∧ (∀ n, F ≤ Fn n) ∧ Tendsto Fn atTop (nhds F) := by
  let A n := reduce n '' K n
  have ha (n) : IsCompact (A n) := (hc n).image (hr n)
  have hsub (n) : sep ⊆ A n := by rw [hDPS];exact Set.iInter_subset _ n
  have hanti : Antitone Fn := by
    apply antitone_nat_of_succ_le
    intro i
    exact (hn (i+1)).2 (Fn i) (fun x hx => (hn i).1 x (hstep i hx))
  have lower (n) : F ≤ Fn n := hs.2 _ (fun x hx => (hn n).1 x (hsub n hx))
  refine ⟨hanti, lower,tendsto_order.2 ⟨fun a h => Eventually.of_forall
    (fun n => h.trans_le (lower n)),?_⟩⟩
  intro b hb
  suffices h : ∃ n, Fn n < b by
    obtain ⟨n,hn'⟩ := h
    exact (eventually_ge_atTop n).mono fun m hm => (hanti hm).trans_lt hn'
  by_contra! h
  let c := (F+b)/2
  let L := fun n => A n ∩ {x | c ≤ fid x}
  have hcl : IsClosed {x | c ≤ fid x} := isClosed_le continuous_const hf
  have hne (n) : (L n).Nonempty := by
    by_contra h0
    have hle : Fn n ≤ c := (hn n).2 c fun x hx =>
      le_of_not_gt (fun hh => h0 ⟨x,hx,hh.le⟩)
    unfold c at hle
    linarith [h n]
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed L
    (fun n => fun _ hx => ⟨hstep n hx.1,hx.2⟩)
    hne ((ha 0).inter_right hcl) (fun n => (ha n).isClosed.inter hcl)
  rw [Set.mem_iInter] at hx
  have hxs : x ∈ sep := by rw [hDPS];exact Set.mem_iInter.mpr fun n => (hx n).1
  have hxc : c ≤ fid x := (hx 0).2
  unfold c at hxc
  linarith [hs.1 x hxs]

/-- Sizes of the extension registers for the bipartite and the two-site
local problems at level n. -/
public theorem register_order (n a b c : ℕ) :
    Fintype.card ((Fin n → Fin a) × Fin b) = a^n * b ∧
    Fintype.card ((Fin n → Fin a) × (Fin n → Fin b) × Fin c) = a^n * b^n * c ∧
    (a^n * b)^2 ≤ (a+b)^(2*(n+1)) := by
  refine ⟨by simp, by simp [mul_assoc], ?_⟩
  rw [mul_comm 2,pow_mul,pow_succ (a+b) n]
  exact Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.le_add_right _ _) _)
    (Nat.le_add_left _ _)) _

end QatlibQuantumMeasurement.Papers.PureEntEst07
