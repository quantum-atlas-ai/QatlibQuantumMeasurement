module

public import QatlibQuantumMeasurement.Papers.FiveBasesPure14.Interleaved
import QatlibQuantumMeasurement.Papers.AdaptCompQST18.Support

/-!
# The fifth measurement and the occupied subspace

The canonical probabilities determine both the support and the first
modulus. The four bases are then selected in that subspace. Zero
coordinates outside it need no divisions and contribute no coherences.
-/

open Matrix QatlibQuantumMeasurement.Concepts.Coherence
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.FiveBasesPure14

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Matrix ι ι ℂ} {n : ℕ}

omit [Fintype ι] [DecidableEq ι] in
private theorem propagate {e : Fin (n+1) → ι}
    (hs : ∀ j, A j j ≠ 0 ↔ ∃ k, e k = j) (u v : ι → ℂ)
    (h0 : u (e 0) = v (e 0)) (hz : ∀ j, A j j = 0 → u j = v j)
    (hu : ∀ k : Fin n, u (e k.succ) * A (e k.castSucc) (e k.castSucc) =
      u (e k.castSucc) * A (e k.castSucc) (e k.succ))
    (hv : ∀ k : Fin n, v (e k.succ) * A (e k.castSucc) (e k.castSucc) =
      v (e k.castSucc) * A (e k.castSucc) (e k.succ)) :
    ∀ j, u j = v j := by
  intro j
  by_cases hj : A j j = 0
  · exact hz _ hj
  obtain ⟨k,rfl⟩ := (hs j).mp hj
  clear hj
  induction k using Fin.induction with
  | zero => exact h0
  | succ k ih =>
      apply mul_right_cancel₀ ((hs _).mpr ⟨k.castSucc,rfl⟩)
      rw [hu,hv,ih]

/-- Adjacent saturation suffices *on the occupied chain*, including
singleton support. This is where the canonical measurement matters. -/
public theorem support_purity (ha : A.PosSemidef) {e : Fin (n+1) → ι}
    (hs : ∀ j, A j j ≠ 0 ↔ ∃ k, e k = j) :
    Pure A ↔ ∀ k : Fin n, A (e k.succ) (e k.castSucc) * A (e k.castSucc) (e k.succ) =
      A (e k.castSucc) (e k.castSucc) * A (e k.succ) (e k.succ) := by
  refine ⟨fun hp _ => hp.saturates _ _, fun h => ?_⟩
  let r := e 0
  rw [reference_iff ha ((hs r).mpr ⟨0,rfl⟩)]
  intro j _
  have id := propagate hs (fun i => A j r * A r i) (fun i => A j i * A r r)
    rfl (fun i hi => by
      have he := AdaptCompQST18.support_reduction_eqA2 ha hi
      rw [(he r).1,(he j).1,mul_zero,zero_mul])
    (fun k => by rw [mul_assoc,columns ha (h k),mul_assoc])
    (fun k => by
      rw [mul_right_comm,columns ha (h k),mul_right_comm]) j
  exact id.trans (mul_comm _ _)

/-- The four bases after support selection identify a pure state among
all positive estimates agreeing with the first basis. -/
public theorem five_bases_unique (ha : A.PosSemidef) (hp : Pure A) (hb : B.PosSemidef)
    (hd : ∀ j, A j j = B j j) {e : Fin (n+1) → ι}
    (hs : ∀ j, A j j ≠ 0 ↔ ∃ k, e k = j)
    (hf : SameFour (A.submatrix e e) (B.submatrix e e)) : A = B := by
  have he (k : Fin n) : A (e k.castSucc) (e k.succ) = B (e k.castSucc) (e k.succ) :=
    four_readouts hf (i := k.castSucc) (j := k.succ) rfl
  have hpb : Pure B := by
    apply (support_purity hb (e := e) (fun j => by rw [← hd]; exact hs j)).mpr
    intro k
    rw [← hb.isHermitian.apply (e k.succ) (e k.castSucc), ← he,
      ha.isHermitian.apply, ← hd, ← hd]
    exact hp.saturates _ _
  have row (l : ι) (hl : A l (e 0) = B l (e 0)) : ∀ j, A l j = B l j := by
    refine propagate hs (A l) (B l) hl (fun j hj => ?_)
      (fun k => columns ha (hp.saturates _ _) _) (fun k => ?_)
    · have hj' : B j j = 0 := by rw [← hd,hj]
      rw [(AdaptCompQST18.support_reduction_eqA2 ha hj l).1,
        (AdaptCompQST18.support_reduction_eqA2 hb hj' l).1]
    · rw [he,hd]
      exact columns hb (hpb.saturates _ _) _
  ext l j
  apply row l _ j
  rw [← ha.isHermitian.apply, ← hb.isHermitian.apply, row (e 0) (hd _) l]

omit [DecidableEq ι] in
/-- The support used in the protocol can always be indexed as a nonempty
list without repetitions, determined by the canonical probabilities. -/
public theorem occupied_subspace (ht : A.trace = 1) :
    ∃ m : ℕ, ∃ e : Fin (m+1) → ι, Function.Injective e ∧
      ∀ j, A j j ≠ 0 ↔ ∃ k, e k = j := by
  classical
  let S := { j // A j j ≠ 0 }
  have hS : Nonempty S := by
    by_contra! he
    have hz (j : ι) : A j j = 0 := by
      by_contra hj
      exact isEmpty_iff.mp he ⟨j,hj⟩
    simp [trace,hz] at ht
  let m := Fintype.card S - 1
  have pos : 0 < Fintype.card S := Fintype.card_pos
  let e := (Fintype.equivFinOfCardEq (show Fintype.card S = m+1 by omega)).symm
  refine ⟨m,fun k => (e k).val,fun _ _ h => e.injective (Subtype.ext h),fun j => ?_⟩
  constructor
  · intro hj
    exact ⟨e.symm ⟨j,hj⟩, by simp⟩
  · rintro ⟨k,rfl⟩
    exact (e k).property

end QatlibQuantumMeasurement.Papers.FiveBasesPure14
