module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Algebra.Star.Pi
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Two-coordinate readout and the saturation of a coherence bound

The two tomography protocols use different phases and different pairs.
Their common purity argument only needs positivity. In particular the
reference test works when some of the *other* populations are zero.
-/

open Matrix
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Concepts.Coherence

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

/-- Vector for the normalized projective measurement when the two
coordinates are distinct and the phase has unit modulus. -/
@[expose] public noncomputable def pair (i j : ι) (z : ℂ) : ι → ℂ :=
  Pi.single i (1 / (Real.sqrt 2 : ℂ)) + Pi.single j (z / (Real.sqrt 2 : ℂ))

/-- Complex embedding of the Born expectation on a two-coordinate vector. -/
@[expose] public noncomputable def readout (A : Matrix ι ι ℂ) (i j : ι) (z : ℂ) : ℂ :=
  star (pair i j z) ⬝ᵥ (A *ᵥ pair i j z)

/-- The phase-dependent part of the expectation is a real quadrature. -/
public theorem readout_eq (A : Matrix ι ι ℂ) (i j : ι) {z : ℂ} (hz : star z * z = 1) :
    readout A i j z = (A i i + A j j + z * A i j + star z * A j i) / 2 := by
  have hs : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)
  have hn : (Real.sqrt 2 : ℂ) ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  unfold readout pair
  rw [star_add, ← Pi.single_star, ← Pi.single_star, add_dotProduct,
    single_dotProduct, single_dotProduct, mulVec_add, mulVec_single, mulVec_single]
  have op (a b : ℂ) : MulOpposite.op a • b = b * a := rfl
  simp only [Pi.add_apply, Pi.smul_apply, op, col_apply,
    star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  rw [Complex.star_def] at hz
  field_simp
  rw [hs]
  linear_combination 2 * A j j * hz

/-- A pure density matrix is a single outer product. Unit trace supplies
normalization whenever this predicate is used for density matrices. -/
@[expose] public def Pure (A : Matrix ι ι ℂ) : Prop :=
  ∃ x : ι → ℂ, ∀ i j, A i j = x i * star (x j)

omit [Fintype ι] [DecidableEq ι] in
/-- Every pair saturates the coherence bound for a pure state. -/
public theorem Pure.saturates (hp : Pure A) (i j : ι) :
    A j i * A i j = A i i * A j j := by
  obtain ⟨x, hx⟩ := hp
  simp only [hx]
  ring

/-- Vanishing of the two-by-two principal minor makes the corresponding
columns dependent. Positivity rules out couplings to other coordinates. -/
public theorem columns (ha : A.PosSemidef) {i j : ι}
    (h : A j i * A i j = A i i * A j j) (l : ι) :
    A l j * A i i = A l i * A i j := by
  let v : ι → ℂ := Pi.single j (A i i) - Pi.single i (A i j)
  have hv (k : ι) : (A *ᵥ v) k = A k j * A i i - A k i * A i j := by
    simp [v, mulVec_sub, mulVec_single, mul_comm]
  have he : A *ᵥ v = 0 := by
    apply ha.dotProduct_mulVec_zero_iff.mp
    conv_lhs => lhs; unfold v
    rw [star_sub, ← Pi.single_star, ← Pi.single_star, sub_dotProduct,
      single_dotProduct, single_dotProduct, hv, hv, h, mul_comm (A j j), mul_comm (A i j)]
    simp
  exact sub_eq_zero.mp ((hv l).symm.trans (congrFun he l))

/-- The all-column reconstruction from a nonzero reference row gives an
outer product without assuming that the tested state is pure. -/
public theorem reference_iff (ha : A.PosSemidef) {i : ι} (hi : A i i ≠ 0) :
    Pure A ↔ ∀ j, j ≠ i → A j i * A i j = A i i * A j j := by
  refine ⟨fun hp j _ => hp.saturates i j, fun h => ?_⟩
  have hd := Complex.nonneg_iff.mp (ha.diag_nonneg (i := i))
  have hs : (Real.sqrt (A i i).re : ℂ) ^ 2 = A i i := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hd.1]
    exact Complex.ext rfl hd.2
  have hn : (Real.sqrt (A i i).re : ℂ) ≠ 0 := fun he =>
    hi (hs.symm.trans (by rw [he]; simp))
  refine ⟨fun k => A k i / (Real.sqrt (A i i).re : ℂ), fun l j => ?_⟩
  have hj : A j i * A i j = A i i * A j j := by
    by_cases he : j = i
    · subst j; rfl
    · exact h j he
  rw [star_div₀, ha.isHermitian.apply, Complex.star_def, Complex.conj_ofReal,
    div_mul_div_comm, ← pow_two, hs, eq_div_iff hi]
  exact columns ha hj l

end QatlibQuantumMeasurement.Concepts.Coherence
