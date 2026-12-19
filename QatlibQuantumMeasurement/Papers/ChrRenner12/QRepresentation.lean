module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Christandl and Renner, Supplement, Theorem 2

Use the coordinate tensor model. The symmetric power is the span of the vectors
whose entries are products of coordinates. The diagonal data on the unit sphere
extend by homogeneity. On each real affine line a polynomial identity then recovers
the mixed matrix elements by evaluation at the imaginary unit.
-/

noncomputable section

open scoped ComplexConjugate InnerProductSpace
open Polynomial

namespace QatlibQuantumMeasurement.Papers.ChrRenner12

variable {ι : Type*} [Fintype ι]

/-- Entries of the pure tensor with all factors equal. -/
def tensorPower (n : ℕ) (x : EuclideanSpace ℂ ι) :
    EuclideanSpace ℂ (Fin n → ι) :=
  WithLp.toLp 2 fun i => ∏ k, x (i k)

/-- Symmetric tensors in the tensor product with its inherited inner product. -/
def symmetricPower (n : ℕ) (ι : Type*) [Fintype ι] :
    Submodule ℂ (EuclideanSpace ℂ (Fin n → ι)) :=
  Submodule.span ℂ (Set.range (tensorPower (ι := ι) n))

/-- The power vector in the symmetric subspace. -/
def coherent (n : ℕ) (x : EuclideanSpace ℂ ι) : symmetricPower n ι :=
  ⟨tensorPower n x, Submodule.subset_span (Set.mem_range_self x)⟩

omit [Fintype ι] in
private theorem tensor_smul (n : ℕ) (t : ℂ) (x : EuclideanSpace ℂ ι) :
    tensorPower n (t • x) = t ^ n • tensorPower n x := by
  ext i
  simp [tensorPower, Finset.prod_mul_distrib]

private theorem mixed_zero {n : ℕ}
    (D : Module.End ℂ (EuclideanSpace ℂ (Fin n → ι)))
    (h : ∀ x, ⟪tensorPower n x, D (tensorPower n x)⟫_ℂ = 0)
    (x y : EuclideanSpace ℂ ι) : ⟪tensorPower n x, D (tensorPower n y)⟫_ℂ = 0 := by
  classical
  let e := EuclideanSpace.basisFun (Fin n → ι) ℂ
  let a := (1/2 : ℂ) • (x + y)
  let b := (Complex.I/2) • (x - y)
  let p : ℂ[X] := ∑ i, ∑ j,
    ((∏ k, (C (conj (a (i k))) + X * C (conj (b (i k))))) *
     (∏ k, (C (a (j k)) + X * C (b (j k))))) * C ⟪e i, D (e j)⟫_ℂ
  have expand (u v : EuclideanSpace ℂ (Fin n → ι)) :
      ⟪u, D v⟫_ℂ = ∑ i, ∑ j, (conj (u i) * v j) * ⟪e i, D (e j)⟫_ℂ := by
    conv_lhs =>
      rw [← e.sum_repr u, ← e.sum_repr v]
    simp only [map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      e, EuclideanSpace.basisFun_repr, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
    simp only [mul_left_comm]
  have hp (z : ℂ) : eval z p =
      ⟪tensorPower n (a + conj z • b), D (tensorPower n (a + z • b))⟫_ℂ := by
    rw [expand]
    simp [p, eval_finsetSum, eval_prod, tensorPower]
    simp only [mul_comm _ z]
  have hz : p = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective Complex.ofReal_injective).mono
    rintro _ ⟨r, rfl⟩
    change eval (r : ℂ) p = eval (r : ℂ) 0
    rw [hp, Complex.conj_ofReal, h, eval_zero]
  have ha : a + conj Complex.I • b = x := by
    ext i
    simp [a, b, smul_smul]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hb : a + Complex.I • b = y := by
    ext i
    simp [a, b, smul_smul]
    ring_nf
    simp [Complex.I_sq]
    ring
  simpa only [hz, eval_zero, ha, hb] using (hp Complex.I).symm

/-- Supplement p. 12. Equality of the Q-functions forces equality of operators,
for arbitrary complex operators, including non-Hermitian ones. -/
public theorem q_representation_unique [Nonempty ι] {n : ℕ}
    (A B : Module.End ℂ (symmetricPower n ι))
    (h : ∀ x : EuclideanSpace ℂ ι, ‖x‖ = 1 →
      ⟪coherent n x, A (coherent n x)⟫_ℂ = ⟪coherent n x, B (coherent n x)⟫_ℂ) :
    A = B := by
  classical
  let S := symmetricPower n ι
  obtain ⟨P, hP⟩ := S.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr S.subtype_injective)
  have hp (u : S) : P (u : EuclideanSpace ℂ (Fin n → ι)) = u :=
    LinearMap.congr_fun hP u
  let D := S.subtype.comp ((A - B).comp P)
  have hD (x : EuclideanSpace ℂ ι) (hx : ‖x‖ = 1) :
      ⟪tensorPower n x, D (tensorPower n x)⟫_ℂ = 0 := by
    change ⟪coherent n x, (A - B) (P (coherent n x : S))⟫_ℂ = 0
    rw [hp, LinearMap.sub_apply, inner_sub_right, h x hx, sub_self]
  have hall (x : EuclideanSpace ℂ ι) : ⟪tensorPower n x, D (tensorPower n x)⟫_ℂ = 0 := by
    obtain ⟨u, hu, t, rfl⟩ : ∃ u : EuclideanSpace ℂ ι, ‖u‖ = 1 ∧ ∃ t : ℂ, t • u = x := by
      by_cases hx : x = 0
      · exact ⟨EuclideanSpace.single (Classical.arbitrary ι) 1, by simp, 0, by simp [hx]⟩
      · exact ⟨(‖x‖⁻¹ : ℂ) • x, norm_smul_inv_norm hx, ‖x‖,
          smul_inv_smul₀ (by exact_mod_cast norm_ne_zero_iff.mpr hx) x⟩
    rw [tensor_smul, map_smul, inner_smul_left, inner_smul_right, hD u hu, mul_zero, mul_zero]
  have hmix (x y) (hx : x ∈ S) (hy : y ∈ S) : ⟪x, D y⟫_ℂ = 0 := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨u, rfl⟩ := hx
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨v, rfl⟩ := hy
        exact mixed_zero D hall u v
      | zero => simp
      | add u v _ _ hu hv => simp [map_add, inner_add_right, hu, hv]
      | smul t v _ hv => simp [map_smul, inner_smul_right, hv]
    | zero => simp
    | add u v _ _ hu hv => simp [inner_add_left, hu, hv]
    | smul t v _ hv => simp [inner_smul_left, hv]
  refine sub_eq_zero.mp (LinearMap.ext fun y => ?_)
  have hv := hmix _ _ ((A - B) y).property y.property
  change ⟪(A - B) y, (A - B) (P (y : S))⟫_ℂ = 0 at hv
  rw [hp] at hv
  exact inner_self_eq_zero.mp hv

end QatlibQuantumMeasurement.Papers.ChrRenner12
