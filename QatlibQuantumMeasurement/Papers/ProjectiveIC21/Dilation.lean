module

public import QatlibQuantumMeasurement.Papers.ProjectiveIC21.Completeness
import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
import Mathlib.Tactic.LinearCombination

/-!
# A projective realization on a space of dimension n²

For Theorem 4 of arXiv:2112.13052v1 we give an isometry directly.
The raw analysis matrix has a row for each computational vector and
two further rows for every unordered pair. Its Gram matrix is positive
definite. Right multiplication by its inverse square root preserves
injectivity of diagonal readout and gives an isometric embedding.
-/

open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Qatlib.Foundations.PureStateMath (Operator IsDensityOperator)

namespace QatlibQuantumMeasurement.Papers.ProjectiveIC21

noncomputable section

variable {n : ℕ}

private abbrev Label (n : ℕ) := Fin n × Fin n

private def raw (n : ℕ) : Matrix (Label n) (Fin n) ℂ :=
  Matrix.of fun a => if a.1=a.2 then Pi.single a.1 1 else
    Pi.single a.1 1 + Pi.single a.2 (if a.1<a.2 then 1 else Complex.I)

private lemma gram (n : ℕ) : ((raw n)ᴴ * raw n).PosDef := by
  apply Matrix.PosDef.conjTranspose_mul_self
  intro x y h
  funext i
  simpa [Matrix.mulVec,raw,dotProduct,Pi.single_apply,ite_mul] using congrFun h (i,i)

private lemma diag_raw (X : Operator n) (i : Fin n) :
    (raw n * X * (raw n)ᴴ) (i,i) (i,i) = X i i := by
  simp [Matrix.mul_apply,raw,Pi.single_apply,ite_mul,mul_ite]

private lemma pair_raw (X : Operator n) (i j : Fin n) (h : i ≠ j) :
    let z : ℂ := if i < j then 1 else Complex.I
    (raw n * X * (raw n)ᴴ) (i,j) (i,j) =
      X i i + z * X j i + (X i j + z * X j j) * star z := by
  intro z
  simp only [Matrix.mul_apply,Matrix.conjTranspose_apply,raw,Matrix.of_apply,h,ite_false,
    Pi.add_apply,star_add,add_mul,mul_add,Finset.sum_add_distrib]
  have hc (k : Fin n) (a : ℂ) : star ((Pi.single j a : Fin n → ℂ) k) = (Pi.single j (star a) : Fin n → ℂ) k := by
    by_cases he : k=j <;> simp [he]
  simp only [hc]
  by_cases hl : i<j <;> simp [Pi.single_apply,ite_mul,mul_ite,z,hl]

private lemma separate {X Y : Operator n} (h : ∀ a, (raw n * X * (raw n)ᴴ) a a =
    (raw n * Y * (raw n)ᴴ) a a) : X = Y := by
  have hd (i : Fin n) : X i i = Y i i := by simpa only [diag_raw] using h (i,i)
  have hp (i j) (hij : i < j) : X i j = Y i j ∧ X j i = Y j i := by
    have ha := h (i,j)
    have hb := h (j,i)
    rw [pair_raw X i j hij.ne,pair_raw Y i j hij.ne,hd i,hd j] at ha
    rw [pair_raw X j i hij.ne',pair_raw Y j i hij.ne',hd i,hd j] at hb
    simp [hij] at ha
    simp [not_lt_of_ge hij.le] at hb
    constructor
    · linear_combination ha/2 - Complex.I/2 * hb +
        (X i j - Y i j - X j i + Y j i) / 2 * Complex.I_sq
    · linear_combination ha/2 + Complex.I/2 * hb +
        (X j i - Y j i - X i j + Y i j) / 2 * Complex.I_sq
  ext i j
  rcases lt_trichotomy i j with hl|rfl|hg
  · exact (hp i j hl).1
  · exact hd i
  · exact (hp j i hg).2

/-- The standard rank-one projectors on the enlarged space. -/
@[expose] public def readout (a : Fin n × Fin n) :
    Matrix (Fin n × Fin n) (Fin n × Fin n) ℂ := Matrix.single a a 1

/-- Projective measurement and its exact frame potential in Theorem 4. -/
public theorem frame_potential (n : ℕ) :
    (∑ a, readout (n:=n) a) = 1 ∧
    (∀ a : Fin n × Fin n, (readout a)ᴴ = readout a ∧
      readout a = vecMulVec (Pi.single a 1) (star (Pi.single a 1))) ∧
    (∀ a b : Fin n × Fin n, readout a * readout b = if a=b then readout a else 0) ∧
    (∑ a : Fin n × Fin n, ∑ b, ‖(readout a * readout b).trace‖^2) = (n:ℝ)^2 := by
  refine ⟨Matrix.sum_single_one,?_,?_,?_⟩
  · intro a
    constructor
    · simp [readout]
    · ext i j
      simp [readout,Matrix.single_apply,vecMulVec_apply,Pi.single_apply,apply_ite];grind
  · intro a b
    by_cases h : a=b
    · subst b; simp [readout]
    · simp [readout,h,Matrix.single_mul_single_of_ne]
  · simp [readout,Matrix.trace_single_mul,Matrix.single_apply,apply_ite,pow_two]

/-- The optimality assertion is for unit-trace projectors. Each diagonal
summand gives one. The compressed IC readout requires at least n² outcomes. -/
public theorem frame_minimum {ι κ : Type*} [Fintype ι] [Fintype κ]
    (M : ι → Operator n) (hp : ∀ i, (M i).PosSemidef)
    (hs : ∑ i, M i = 1) (hi : Determines M)
    (P : ι → Matrix κ κ ℂ) (ht : ∀ i, (P i).trace = 1) (hq : ∀ i, P i * P i = P i) :
    (n:ℝ)^2 ≤ ∑ i, ∑ j, ‖(P i * P j).trace‖^2 := by
  classical
  obtain ⟨s,_⟩ := (rank_criterion M hp hs).2.mp hi
  have h := Fintype.card_le_of_embedding s
  rw [Fintype.card_fin] at h
  calc
    _ ≤ ∑ _ : ι, (1:ℝ) := by simp;exact_mod_cast h
    _ ≤ _ := by
      apply Finset.sum_le_sum
      intro i _
      simpa [hq,ht] using Finset.single_le_sum
        (f:=fun j => ‖(P i * P j).trace‖^2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ i)

/-- Direct construction in dimension n². The embedding sends every density
operator to a density operator and the projective probabilities distinguish
all inputs. -/
public theorem projective_realization (n : ℕ) :
    ∃ V : Matrix (Fin n × Fin n) (Fin n) ℂ, Vᴴ * V = 1 ∧
      (∀ X : Operator n, IsDensityOperator X →
        (V * X * Vᴴ).PosSemidef ∧ (V * X * Vᴴ).trace = 1) ∧
      ∀ X Y : Operator n, (∀ a, (readout a * (V * X * Vᴴ)).trace =
        (readout a * (V * Y * Vᴴ)).trace) → X = Y := by
  let S := CFC.sqrt ((raw n)ᴴ * raw n)
  have hh : S⁻¹.IsHermitian := (Matrix.nonneg_iff_posSemidef.mp
    (CFC.sqrt_nonneg ((raw n)ᴴ * raw n))).isHermitian.inv
  have hg := (gram n).posSemidef.nonneg
  have he : S*S = (raw n)ᴴ * raw n := CFC.sqrt_mul_sqrt_self _ hg
  have hu : IsUnit S.det := (Matrix.isUnit_iff_isUnit_det S).mp
    ((CFC.isUnit_sqrt_iff _ hg).mpr (gram n).isUnit)
  let V := raw n * S⁻¹
  have hv : Vᴴ * V = 1 := by
    unfold V
    rw [conjTranspose_mul,hh.eq,Matrix.mul_assoc,
      ← Matrix.mul_assoc (raw n)ᴴ,← he,← Matrix.mul_assoc,← Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu,one_mul,Matrix.mul_nonsing_inv _ hu]
  refine ⟨V,hv,fun X hX => ⟨hX.1.mul_mul_conjTranspose_same V,?_⟩,?_⟩
  · rw [trace_mul_comm,← Matrix.mul_assoc,hv,one_mul,hX.2]
  intro X Y h
  have ht : S⁻¹ * X * S⁻¹ = S⁻¹ * Y * S⁻¹ := by
    apply separate
    intro a
    simpa only [readout,trace_single_mul,one_smul,V,conjTranspose_mul,hh.eq,
      Matrix.mul_assoc] using h a
  have hs (A : Operator n) : S*(S⁻¹*A*S⁻¹)*S = A := by
    rw [← Matrix.mul_assoc,← Matrix.mul_assoc,Matrix.mul_nonsing_inv _ hu,
      one_mul,Matrix.mul_assoc,Matrix.nonsing_inv_mul _ hu,mul_one]
  exact (hs X).symm.trans ((congrArg (fun A => S*A*S) ht).trans (hs Y))

end
end QatlibQuantumMeasurement.Papers.ProjectiveIC21
