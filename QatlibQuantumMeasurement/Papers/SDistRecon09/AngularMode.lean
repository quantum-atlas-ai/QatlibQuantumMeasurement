module

public import QatlibQuantumMeasurement.Papers.SDistRecon09.RadialInverse
public import QatlibQuantumMeasurement.Papers.SDistRecon09.DerivativeInverse
public import QatlibQuantumMeasurement.Papers.MolFourier21.Azimuthal
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Linking the angular data of Eq. (16) to both inversion formulas

We use the Fock entries of the density and displaced kernel. Square
summability of each array makes the trace series absolutely summable.
Angular integration then selects exactly m=n+k, including k=0. This
avoids putting any decay assumption on individual density entries.
-/

open MeasureTheory
open scoped Real
open QatlibQuantumMeasurement.Papers.MolFourier21

@[expose] public section

namespace QatlibQuantumMeasurement.Papers.SDistRecon09

/-- Fock matrix entry condition, satisfied in particular by
Hilbert–Schmidt operators. -/
def SquareSummableEntries (T : ℕ → ℕ → ℂ) : Prop :=
  Summable fun p : ℕ × ℕ => ‖T p.2 p.1‖ ^ 2

/-- The trace expanded in the Fock basis on p. 10, just before (16).
The first index of ρ is m and the first index of K is n. -/
noncomputable def angularTrace (ρ K : ℕ → ℕ → ℂ) (θ : ℝ) : ℂ :=
  ∑' p : ℕ × ℕ, (ρ p.2 p.1 * K p.1 p.2) * mode ((p.1 : ℤ) - p.2) θ

/-- The k-th angular Fourier coefficient in (16). -/
noncomputable def measuredMode (ρ : ℕ → ℕ → ℂ) (K : ℝ → ℕ → ℕ → ℂ) (k : ℕ) (r : ℝ) : ℂ :=
  ∫ θ in (0 : ℝ)..2*π, angularTrace ρ (K r) θ / (2*π : ℂ) * mode k θ

private lemma phase_norm (m : ℤ) (t : ℝ) : ‖mode m t‖ = 1 := by
  simp [mode, Complex.norm_exp, Complex.mul_re]

/-- Formula (16) for infinite arrays of Fock entries. -/
theorem measured_mode_eq16 (ρ : ℕ → ℕ → ℂ) (K : ℝ → ℕ → ℕ → ℂ) (k : ℕ)
    (hρ : SquareSummableEntries ρ) (hK : ∀ r, SquareSummableEntries (K r)) :
    measuredMode ρ K k = fun r => ∑' n, ρ (n+k) n * K r n (n+k) := by
  funext r
  let μ := volume.restrict (Set.Ioc 0 (2*π))
  let Z := fun p : ℕ × ℕ => ρ p.2 p.1 * K r p.1 p.2
  let F := fun (p : ℕ × ℕ) (t : ℝ) => Z p / (2*π : ℂ) *
    mode ((p.1 : ℤ) - p.2) t * mode k t
  have hz : Summable fun p => ‖Z p‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) ?_
      (hρ.add (hK r).prod_symm)
    intro p
    change ‖ρ p.2 p.1 * K r p.1 p.2‖ ≤ ‖ρ p.2 p.1‖^2 + ‖K r p.1 p.2‖^2
    rw [norm_mul]
    nlinarith [sq_nonneg (‖ρ p.2 p.1‖ - ‖K r p.1 p.2‖)]
  have hi (p : ℕ × ℕ) : Integrable (F p) μ :=
    (show Continuous (F p) by unfold F mode; fun_prop).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hs : Summable fun p => ∫ t, ‖F p t‖ ∂μ := by
    simp only [F, norm_mul, norm_div, phase_norm, mul_one, integral_const, smul_eq_mul]
    exact (hz.div_const _).mul_left _
  have he (t : ℝ) : angularTrace ρ (K r) t / (2*π : ℂ) * mode k t = ∑' p, F p t := by
    unfold angularTrace
    rw [div_eq_mul_inv, ← tsum_mul_right, ← tsum_mul_right]
    exact tsum_congr fun p => by unfold F Z; ring
  have hpi : (0 : ℝ) ≤ 2*π := by positivity
  have hv (p : ℕ × ℕ) : (∫ t, F p t ∂μ) = if p.2 = p.1+k then Z p else 0 := by
    have h := project_block (-(k:ℤ)) ((p.1:ℤ), (p.2:ℤ)) (Z p)
    rw [intervalIntegral.integral_of_le hpi] at h
    simpa only [order, neg_neg, show (p.1:ℤ)-p.2 = -(k:ℤ) ↔ p.2=p.1+k by omega] using h
  unfold measuredMode
  rw [intervalIntegral.integral_of_le hpi]
  simp_rw [he]
  rw [← integral_tsum_of_summable_integral_norm hi hs]
  have hsi : Summable (fun p => ∫ t, F p t ∂μ) :=
    (hasSum_integral_of_summable_integral_norm hi hs).summable
  rw [hsi.tsum_prod]
  refine tsum_congr fun n => ?_
  simp only [hv]
  rw [tsum_eq_single (n+k) (fun i h => by simp [h]), ite_eq_left rfl]

/-- Equation (21) directly from angular traces. The only special-function
premises are the kernel entries (14) and the cited Laguerre orthogonality.
The density entries are bounded by one and both Fock arrays are square
summable, with no finite cutoff. -/
theorem measured_inverse_eq21 (ρ : ℕ → ℕ → ℂ) (K : ℝ → ℕ → ℕ → ℂ)
    (hρ : SquareSummableEntries ρ) (hK : ∀ r, SquareSummableEntries (K r))
    (k n : ℕ) (z : ℝ) (hz : z ∈ Set.Ioo (-1 : ℝ) 0)
    (hb : ∀ m, ‖ρ (m+k) m‖ ≤ 1) (hl : LaguerreOrthogonal k)
    (he : ∀ r m, K r m (m+k) = (radialKernel z k m r : ℂ)) :
    2 * (∫ r in Set.Ioi (0 : ℝ), measuredMode ρ K k r * radialKernel z⁻¹ k n r * r) =
      ρ (n+k) n := by
  rw [measured_mode_eq16 ρ K k hρ hK]
  simp_rw [he]
  exact radial_inverse_eq21 k n hl z hz (fun i => ρ (i+k) i) hb

/-- Equation (27) with the k-th mode taken by angular integration, and
the inverse series proved to converge to the density matrix entry. -/
theorem measured_inverse_eq27 (ρ : ℕ → ℕ → ℂ) (K : ℝ → ℕ → ℕ → ℂ)
    (hρ : SquareSummableEntries ρ) (hK : ∀ r, SquareSummableEntries (K r))
    (k n : ℕ) (z : ℂ) (hz : ‖z‖ < 1/2)
    (hb : ∀ m, ‖ρ (m+k) m‖ ≤ 1)
    (he : ∀ r m, K r m (m+k) = polynomialKernel k m z r) :
    HasSum (fun p : ℕ =>
      (fockWeight k n : ℂ)⁻¹ * (p.choose n : ℂ) *
      ((p+k).factorial / ((2*p+k).factorial : ℂ)) *
      ((-z)^(p-n) / (1-z)^(2*p+k+1)) *
      iteratedDeriv (2*p+k) (fun r : ℝ => Complex.exp ((1-z)*r^2) * measuredMode ρ K k r) 0)
      (ρ (n+k) n) := by
  rw [measured_mode_eq16 ρ K k hρ hK]
  simp_rw [he]
  exact derivative_inverse_eq27 k n z hz (fun i => ρ (i+k) i) hb

end QatlibQuantumMeasurement.Papers.SDistRecon09
