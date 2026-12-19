module

public import QatlibQuantumMeasurement.Papers.InlinePhoton18.CouplerCounts

/-!
# Six symmetric detectors, Figs. 1 and 2

At the normalized detuning b²=1/3 the three analyzer axes are
orthogonal. The quadratic form below is in equal-norm Pauli coordinates.
It gives singular values √6 for the identity and √2 for each Pauli axis.
-/

open Matrix Complex

namespace QatlibQuantumMeasurement.Papers.InlinePhoton18

/-- Pauli coordinates with the same Hilbert–Schmidt norm for all four axes. -/
public noncomputable def pauliInput (t x y z : ℝ) : ModeMatrix :=
  !![(t:ℂ)+z, (x:ℂ)-I*y; (x:ℂ)+I*y, (t:ℂ)-z]

/-- Squared norm of the readout pair at one cross section. -/
public noncomputable def pairPower (b c θ : ℝ) (ρ : ModeMatrix) : ℝ :=
  (detectorCount b c θ 0 ρ).re ^ 2 + (detectorCount b c θ 1 ρ).re ^ 2

private theorem pair_pi (b c θ : ℝ) (ρ : ModeMatrix) :
    pairPower b c (θ+Real.pi) ρ = pairPower b c θ ρ := by
  simp only [pairPower, detectorCount_add_pi]

set_option maxRecDepth 3000 in
set_option maxHeartbeats 460000 in
/-- Exact single-photon readout Gram form at z=0,L/3,2L/3. In particular
the least-to-greatest singular value ratio in these coordinates is 1/√3. -/
public theorem six_clicks_power (b c : ℝ) (hb : b^2 = 1/3) (hc : c^2 = 2/3) (t x y z : ℝ) :
    let ρ := pauliInput t x y z
    pairPower b c 0 ρ + pairPower b c (2*Real.pi/3) ρ + pairPower b c (4*Real.pi/3) ρ =
      6*t^2 + 2*(x^2+y^2+z^2) := by
  intro ρ
  rw [show 2*Real.pi/3 = -(Real.pi/3)+Real.pi by ring,
    show 4*Real.pi/3 = Real.pi/3+Real.pi by ring, pair_pi, pair_pi]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hc4 : c ^ 4 = 4/9 := by rw [show 4 = 2*2 by rfl, pow_mul,hc]; norm_num
  have hc3 : c^3 = c*(2/3) := by rw [show 3=1+2 by rfl,pow_add,pow_one,hc]
  have hb3 : b^3 = b*(1/3) := by rw [show 3=1+2 by rfl,pow_add,pow_one,hb]
  have hb4 : b^4 = 1/9 := by rw [show 4=2*2 by rfl,pow_mul,hb]; norm_num
  norm_num [pairPower, detectorCount, analysisProjector, transfer, ρ, pauliInput, trace_fin_two,
    Matrix.mul_apply, Fin.sum_univ_two, vecHead, vecTail, vecMulVec, Real.sin_pi_div_three, Real.cos_pi_div_three,
    Real.sin_neg, Real.cos_neg, Complex.mul_re, Complex.mul_im]
  norm_num [show (starRingEnd ℂ) 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num, map_add, map_one]]
  ring_nf
  norm_num [hb,hc,hc4,hc3,hb3,hb4,h3,show Real.sqrt 3 ^ 4 = 9 by rw [show 4 = 2*2 by rfl, pow_mul,h3]; norm_num]
  all_goals ring

end QatlibQuantumMeasurement.Papers.InlinePhoton18
