module

public import QatlibQuantumMeasurement.Papers.LocalDataQST14.LocalDataReconstruction
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds

/-!
# Local errors and a spectral gap

Each reduced matrix may live on a different subsystem. The locality
equation identifies the corresponding energy differences there.
-/

open Matrix Finset Filter
open scoped ComplexOrder Matrix.Norms.L2Operator Topology
namespace QatlibQuantumMeasurement.Papers.LocalDataQST14
variable {d : ℕ} {ι : Type*} [Fintype ι]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

/-- Equations (16)–(18) and (38) with the actual trace and operator norms. -/
public theorem gap_estimate {X H P : M} (hx : IsState X)
    (dims : ι → ℕ) (R D : ∀ i, Matrix (Fin (dims i)) (Fin (dims i)) ℂ)
    {ε c Δ : ℝ} (hc : 0 ≤ c) (hd : 0 < Δ)
    (he : ∀ i, (D i).traceNorm ≤ ε) (hn : ∀ i, ‖R i‖ ≤ c)
    (locality : (H*X).trace = ∑ i, (R i*D i).trace)
    (gap : (H-Δ • P).PosSemidef) :
    (H*X).trace.re ≤ Fintype.card ι*c*ε ∧
      (P*X).trace.re ≤ Fintype.card ι*c*ε/Δ := by
  have hu : (H*X).trace.re ≤ Fintype.card ι*c*ε := by
    rw [locality,Complex.re_sum,mul_assoc]
    calc
      _ ≤ ∑ _ : ι, c*ε := sum_le_sum fun i _ =>
        (Complex.re_le_norm _).trans ((abs_trace_le_traceNorm _).trans
          ((traceNorm_mul_le_opNorm_traceNorm _ _).trans
            (mul_le_mul (hn i) (he i) (traceNorm_nonneg _) hc)))
      _ = _ := by simp
  have hb := (FirstOrder10.trace_mul_posSemidef_re_nonneg gap hx.1).1
  rw [sub_mul,Matrix.smul_mul,trace_sub,trace_smul,Complex.sub_re,Complex.smul_re,smul_eq_mul] at hb
  exact ⟨hu,(le_div_iff₀ hd).mpr (by linarith)⟩

/-- If Δ≥L⁻ᵏ and ε≤L⁻⁽ᴰ⁺ᵏ⁺¹⁾, the excited weight tends to zero.
This makes the sufficient inverse-polynomial accuracy explicit. -/
public theorem polynomial_overlap (D k : ℕ) (c : ℝ) (hc : 0≤c)
    (ε Δ weight : ℕ → ℝ)
    (h : ∀ᶠ L in atTop, 0 ≤ ε L ∧ ε L ≤ ((L:ℝ)^(D+k+1))⁻¹ ∧
      ((L:ℝ)^k)⁻¹ ≤ Δ L ∧ 0 ≤ weight L ∧ weight L ≤ (L:ℝ)^D*c*ε L/Δ L) :
    Tendsto weight atTop (𝓝 0) := by
  have hu : Tendsto (fun L : ℕ => c/(L:ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [h] with L hL using hL.2.2.2.1
  filter_upwards [h,eventually_gt_atTop 0] with L hL hl
  obtain ⟨he,ht,hd,_,hb⟩ := hL
  have hp : 0 < (L:ℝ) := by positivity
  calc
    weight L ≤ _ := hb
    _ ≤ (L:ℝ)^D*c*((L:ℝ)^(D+k+1))⁻¹ / ((L:ℝ)^k)⁻¹ :=
      div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left ht (by positivity)) (by positivity) hd
    _ = _ := by rw [pow_succ,pow_add];field_simp
end QatlibQuantumMeasurement.Papers.LocalDataQST14
