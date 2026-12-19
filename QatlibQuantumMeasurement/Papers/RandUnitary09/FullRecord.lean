module

public import QatlibQuantumMeasurement.Papers.RandUnitary09.PureRecord

/-!
# Identifiability from the first d²−d+1 observations

For d=2 the three independent traceless probes already separate all
trace-one matrices. In higher dimensions we combine the Haar rank
calculation with the pure-state result from Section III.
-/

open Matrix MeasureTheory MeasureTheory.Measure

namespace QatlibQuantumMeasurement.Papers.RandUnitary09

local notation "Q" => Matrix (Fin 2) (Fin 2) ℂ

/-- The small-dimensional endpoint where the three-index formula does
not apply. Any two equal-trace matrices with the same three readings
coincide on a saturated qubit orbit. -/
public theorem qubit_saturated_injective (u : unitary Q) (O : Q) (ht : O.trace = 0)
    (hi : LinearIndependent ℂ (fun t : Fin 3 => orbit u O t.val))
    (X Y : Q) (h : X.trace = Y.trace)
    (he : ∀ t : Fin 3, (orbit u O t.val * X).trace = (orbit u O t.val * Y).trace) :
    X = Y := by
  let L := Matrix.traceLinearMap (Fin 2) ℂ ℂ
  let A := fun t : Fin 3 => orbit u O t.val
  have hs : Function.Surjective L := fun z => ⟨single 0 0 z, trace_single_eq_same (0 : Fin 2) z⟩
  have hdim := LinearMap.finrank_range_add_finrank_ker L
  rw [LinearMap.range_eq_top.mpr hs, finrank_top, Module.finrank_self,
    Module.finrank_matrix] at hdim
  simp at hdim
  have hb : Submodule.span ℂ (Set.range A) = LinearMap.ker L := by
    apply Submodule.eq_of_le_of_finrank_le
    · rw [Submodule.span_le]
      rintro _ ⟨t,rfl⟩
      change (orbit u O t.val).trace = 0
      have hm : (u : Q) * 1 * (u : Q)ᴴ = 1 := by rw [Matrix.mul_one]; exact u.2.2
      simpa [ht] using trace_orbit_mul_eq (u : Q) O 1 hm t.val
    have h3 : Module.finrank ℂ (Submodule.span ℂ (Set.range A)) = 3 :=
      (finrank_span_eq_card hi).trans (Fintype.card_fin _)
    omega
  rw [Matrix.ext_iff_trace_mul_left]
  intro Z
  let W := Z - (Z.trace / 2) • (1 : Q)
  have hw : W ∈ Submodule.span ℂ (Set.range A) := by
    rw [hb, LinearMap.mem_ker]
    change W.trace = 0
    rw [show W = _ from rfl, trace_sub, trace_smul, trace_one, Fintype.card_fin,
      smul_eq_mul]
    push_cast
    ring
  have hh : (W * X).trace = (W * Y).trace := by
    clear_value W
    induction hw using Submodule.span_induction with
    | mem x hx => obtain ⟨t,rfl⟩ := hx; exact he t
    | zero => simp
    | add x y _ _ hx hy => rw [Matrix.add_mul, Matrix.add_mul, trace_add, trace_add, hx, hy]
    | smul a x _ hx => rw [Matrix.smul_mul, Matrix.smul_mul, trace_smul, trace_smul, hx]
  simpa only [W, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, trace_sub, trace_smul,
    h, sub_left_inj] using hh

variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "G" => unitary M
local notation "S" => Matrix.specialUnitaryGroup (Fin d) ℂ

/-- The Haar orbit and independent Haar pure input of §§II–III.
With prior purity and zero noise the first d²−d+1 readings identify the
state almost surely. The Haar column gives a normalized state. -/
public theorem haar_pure_record [NeZero d] (hd : 2 ≤ d)
    [MeasurableSpace S] [BorelSpace S] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure S) [IsMulLeftInvariant ν] [SFinite ν]
    (μ : Measure G) [IsHaarMeasure μ] [SFinite μ]
    (O : M) (ho : O.IsHermitian) (ht : O.trace = 0) (hn : O ≠ 0) :
    ∀ᵐ (u : S) ∂ν, ∀ᵐ (w : G) ∂μ, let x := fun i => (w : M) i 0
      (rayMatrix x).trace = 1 ∧
      ∀ y : Fin d → ℂ, (rayMatrix y).trace = 1 →
        (∀ t : Fin (d*d-d+1),
          (orbit u O t.val * rayMatrix x).trace = (orbit u O t.val * rayMatrix y).trace) →
        rayMatrix x = rayMatrix y := by
  have hw (w : G) : (rayMatrix (fun i => (w : M) i 0)).trace = 1 := by
    have hu := congrArg (fun X : M => X 0 0) (show (w : M)ᴴ * (w : M) = 1 from w.2.1)
    simpa only [trace, diag_apply, rayMatrix, vecMulVec_apply, Pi.star_apply,
      mul_apply, conjTranspose_apply, one_apply_eq, mul_comm] using hu
  filter_upwards [haar_saturation_eq11 ν O ho ht hn] with u hu
  rcases hd.eq_or_lt with he | h
  · subst d
    refine ae_of_all _ fun w => ⟨hw w, fun y hy hh => ?_⟩
    exact qubit_saturated_injective ⟨u.1,u.2.1⟩ O ht hu.1 _ _ ((hw w).trans hy.symm) hh
  filter_upwards [saturated_pure_reconstruction h μ ⟨u.1,u.2.1⟩ O hu.1] with w hw'
  exact ⟨hw w, fun y _ hy => hw' y hy⟩

end QatlibQuantumMeasurement.Papers.RandUnitary09
