module

public import QatlibQuantumMeasurement.Papers.Saini25.Tangent
public import Mathlib.Analysis.Matrix.Order
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas
import Mathlib.Tactic.LinearCombination

/-! ## Frame inequalities, equations (7)–(13)

The residual at an outcome is a positive quadratic form. Equality
makes each effect commute with the SLD. Informational completeness
then gives a scalar SLD, even when some pairs of effects are orthogonal.
-/

@[expose] public section
open Matrix Complex
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open QatlibQuantumMeasurement.Papers.FirstOrder10

namespace QatlibQuantumMeasurement.Papers.Saini25
noncomputable section
variable {d : ℕ} {J : Type*} [Fintype J]
local notation "M" => Matrix (Fin d) (Fin d) ℂ

def metric (ρ X Y : M) := (ρ * X * Y).trace.re

def mass (ρ Y : M) := (ρ * Y).trace.re

def fisher (ρ : M) (E : J → M) (X Y : M) :=
  ∑ i, metric ρ X (E i) * metric ρ Y (E i) / mass ρ (E i)

private theorem symm {ρ X Y : M} (hr : ρ.IsHermitian) (hx : X.IsHermitian)
    (hy : Y.IsHermitian) : metric ρ X Y = metric ρ Y X := by
  have h : star (ρ * X * Y).trace = (ρ * Y * X).trace := by
    rw [← trace_conjTranspose,conjTranspose_mul,conjTranspose_mul,hr.eq,hx.eq,hy.eq,
      ← Matrix.mul_assoc,trace_mul_cycle]
  rw [metric,metric,← h,star_def,conj_re]

private theorem faithful {ρ Y : M} (hr : ρ.PosDef) (hy : Y.PosSemidef)
    (h : mass ρ Y = 0) : Y = 0 := by
  have he := posSemidef_mul_eq_zero_of_trace_re_eq_zero hr.posSemidef hy h
  exact hr.isUnit.mul_left_cancel (by rw [he,mul_zero])

private theorem vanish {ρ D Y : M} (hr : ρ.PosDef) (hy : Y.PosSemidef)
    (hd : D.IsHermitian) (h : mass ρ (D * Y * D) = 0) : Y * D = 0 := by
  have hp : (D * Y * D).PosSemidef := by
    simpa only [hd.eq] using hy.conjTranspose_mul_mul_same D
  have he := faithful hr hp h
  have hs : (D * D).PosSemidef := by
    simpa only [hd.eq] using posSemidef_conjTranspose_mul_self D
  have ht : (Y * (D*D)).trace.re = 0 := by
    rw [← Matrix.mul_assoc,trace_mul_cycle,he,trace_zero,zero_re]
  have hz := posSemidef_mul_eq_zero_of_trace_re_eq_zero hy hs ht
  apply Matrix.self_mul_conjTranspose_eq_zero.mp
  rw [conjTranspose_mul,hd.eq,← Matrix.mul_assoc,Matrix.mul_assoc Y D D,hz,zero_mul]

private theorem square_pos {ρ X : M} (hr : ρ.PosDef) (hx : X.IsHermitian) (hn : X ≠ 0) :
    0 < metric ρ X X := by
  have hs : (X * X).PosSemidef := by simpa only [hx.eq] using posSemidef_conjTranspose_mul_self X
  rw [metric,Matrix.mul_assoc]
  refine lt_of_le_of_ne (trace_mul_posSemidef_re_nonneg hr.posSemidef hs).1 ?_
  intro he
  apply hn
  exact Matrix.conjTranspose_mul_self_eq_zero.mp (by rw [hx.eq,faithful hr hs he.symm])

private theorem gap {ρ X Y : M} (hr : ρ.PosDef) (hx : X.IsHermitian) (hy : Y.PosSemidef)
    (hn : Y ≠ 0) :
    let p := mass ρ Y
    let q := metric ρ X Y
    let g := mass ρ (X * Y * X) - q*q/p
    0 ≤ g ∧ (g = 0 → Commute Y X) := by
  intro p q g
  have hp : p ≠ 0 := fun h => hn (faithful hr hy h)
  let c := q/p
  let D := X - (c:ℂ) • (1:M)
  have hd : D.IsHermitian := hx.sub (by simp [Matrix.IsHermitian])
  have he : mass ρ (D * Y * D) = g := by
    have hxy : (ρ * Y * X).trace.re = q := symm hr.isHermitian hy.isHermitian hx
    simp only [mass,D,Matrix.sub_mul,Matrix.mul_sub, Matrix.smul_mul,Matrix.mul_smul,
      one_mul,mul_one, ← Matrix.mul_assoc, trace_sub,trace_smul,smul_eq_mul,sub_re,
      re_ofReal_mul,hxy]
    unfold g
    rw [Matrix.mul_assoc ρ X Y,Matrix.mul_assoc ρ (X * Y) X]
    rw [← Matrix.mul_assoc ρ X Y]
    change mass ρ (X*Y*X) - c*q - c*(q - c*p) = _
    unfold c
    field_simp
    ring
  have hs : (D * Y * D).PosSemidef := by
    simpa only [hd.eq] using hy.conjTranspose_mul_mul_same D
  refine ⟨he ▸ (trace_mul_posSemidef_re_nonneg hr.posSemidef hs).1,?_⟩
  intro hg
  have hz := vanish hr hy hd (he.trans hg)
  have hz' := congrArg Matrix.conjTranspose hz
  rw [conjTranspose_mul,hy.isHermitian.eq, hd.eq,conjTranspose_zero] at hz'
  unfold D at hz hz'
  rw [Matrix.mul_sub, Matrix.mul_smul, mul_one] at hz
  rw [Matrix.sub_mul, Matrix.smul_mul, one_mul] at hz'
  exact (sub_eq_zero.mp hz).trans (sub_eq_zero.mp hz').symm

/-- Equation (10) and its rigidity on the full-rank cone. -/
theorem frame_contraction {ρ X : M} (hr : ρ.PosDef) (hx : X.IsHermitian)
    (E : J → M) (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0)
    (hs : ∑ i, E i = 1) (hi : Submodule.span ℂ (Set.range E) = ⊤) :
    fisher ρ E X X ≤ metric ρ X X ∧
    (fisher ρ E X X = metric ρ X X → ∃ c : ℂ, X = c • (1:M)) := by
  let g := fun i => mass ρ (X*E i*X) - metric ρ X (E i)*metric ρ X (E i)/mass ρ (E i)
  have hg (i) : 0 ≤ g i := (gap hr hx (hp i) (hn i)).1
  have he : (∑ i, g i) = metric ρ X X - fisher ρ E X X := by
    simp only [g,Finset.sum_sub_distrib,mass,← re_sum,← trace_sum,← Matrix.mul_sum,
      ← Finset.sum_mul,hs,one_mul,fisher,metric,Matrix.mul_assoc]
  constructor
  · exact sub_nonneg.mp (he ▸ Finset.sum_nonneg (fun i _ => hg i))
  intro h
  have hc (i) : Commute (E i) X :=
    (gap hr hx (hp i) (hn i)).2 ((Finset.sum_eq_zero_iff_of_nonneg
      (fun i _ => hg i)).mp (he.trans (sub_eq_zero.mpr h.symm)) i (Finset.mem_univ i))
  have hall (A : M) : Commute A X := by
    obtain ⟨c,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ (v:=E) (x:=A)).mp
      (by rw [hi];trivial)
    change _ * X = X * _
    simp only [Matrix.mul_sum,Finset.sum_mul,Matrix.mul_smul,Matrix.smul_mul,fun i => (hc i).eq]
  obtain ⟨c,hc'⟩ := mem_range_scalar_of_commute_single («M» := X) (fun i j _ => hall _)
  refine ⟨c,hc'.symm.trans ?_⟩
  ext i j
  by_cases hij : i=j <;> simp [Matrix.scalar_apply,hij]

/-- Full rank puts the affine SLD curve of (13) inside the state
space for a two-sided neighborhood of the origin. -/
theorem local_model [NeZero d] {ρ X : M} (hr : ρ.PosDef) (ht : ρ.trace = 1)
    (hx : X.IsHermitian) (hc : mass ρ X = 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ θ : ℝ, |θ| < ε →
      (ρ + (θ:ℂ) • tangentMap X ρ).PosSemidef ∧ (ρ + (θ:ℂ) • tangentMap X ρ).trace = 1 := by
  let D := tangentMap X ρ
  have hd : D.IsHermitian := tangentMap_isHermitian hx hr.isHermitian
  have hs := isStrictlyPositive_iff_posDef.mpr hr
  obtain ⟨r,hp,hle⟩ := (CFC.exists_pos_algebraMap_le_iff ρ hs.isSelfAdjoint).2
    (fun _ h => hs.spectrum_pos h)
  refine ⟨r/(‖D‖+1), by positivity, fun θ hθ => ⟨?_,trace_affine_path _ _ hx hr.isHermitian ht hc θ⟩⟩
  have he : ‖(θ:ℂ) • D‖ ≤ r := by
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    have h := (lt_div_iff₀ (by positivity : 0 < ‖D‖+1)).mp hθ
    nlinarith [abs_nonneg θ]
  have hh : ((θ:ℂ) • D).IsHermitian := by simp [Matrix.IsHermitian,hd.eq]
  have hl := IsSelfAdjoint.neg_algebraMap_norm_le_self _ hh.isSelfAdjoint
  rw [Algebra.algebraMap_eq_smul_one] at hl hle
  rw [← nonneg_iff_posSemidef]
  exact neg_le_iff_add_nonneg'.mp (le_trans
    (neg_le_neg ((smul_le_smul_of_nonneg_right he (zero_le_one : (0:M) ≤ 1)).trans hle)) hl)

/-- The measurement frame of (5)–(8), applied to an operator. -/
def frame (ρ : M) (E : J → M) (X : M) : M :=
  ∑ i, (metric ρ X (E i) / mass ρ (E i)) • E i

/-- The weighted metric realizes the symmetric frame form (7) exactly. -/
theorem pairing (ρ : M) (E : J → M) (X Y : M) :
    metric ρ X (frame ρ E Y) = fisher ρ E X Y ∧ fisher ρ E X Y = fisher ρ E Y X := by
  constructor
  · simp only [frame,metric,Matrix.mul_sum,Matrix.mul_smul,trace_sum,trace_smul,re_sum,
      fisher]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Complex.real_smul]
    ring
  exact Finset.sum_congr rfl fun i _ => by rw [mul_comm]

private theorem mass_pos {ρ E : M} (hr : ρ.PosDef) (hp : E.PosSemidef) (hn : E ≠ 0) :
    0 < mass ρ E :=
  lt_of_le_of_ne (trace_mul_posSemidef_re_nonneg hr.posSemidef hp).1
    (fun h => hn (faithful hr hp h.symm))

/-- The frame fixes the identity. -/
theorem identity_vector {ρ : M} (hr : ρ.PosDef) (E : J → M)
    (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0) (hs : ∑ i, E i = 1) :
    frame ρ E 1 = 1 := by
  have he (i) : metric ρ 1 (E i) / mass ρ (E i) = 1 := by
    rw [metric,mul_one]
    exact div_self (mass_pos hr (hp i) (hn i)).ne'
  simp [frame,he,hs]

/-- Informational completeness on the Hermitian space makes the frame
strictly positive there. -/
theorem strict_information {ρ X : M} (hr : ρ.PosDef) (hx : X.IsHermitian)
    (hX : X ≠ 0) (E : J → M) (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0)
    (hi : X ∈ Submodule.span ℝ (Set.range E)) : 0 < fisher ρ E X X := by
  have he : ∃ i, metric ρ X (E i) ≠ 0 := by
    by_contra! hz
    have h0 : ∀ Y ∈ Submodule.span ℝ (Set.range E), metric ρ X Y = 0 := by
      intro Y hY
      induction hY using Submodule.span_induction with
      | mem Y h => obtain ⟨i,rfl⟩ := h;exact hz i
      | zero => simp [metric]
      | add A B _ _ ha hb => simpa [metric,Matrix.mul_add] using congrArg₂ (· + ·) ha hb
      | smul c A _ ha =>
        unfold metric at *
        simp [Complex.real_smul,ha]
    exact (square_pos hr hx hX).ne' (h0 X hi)
  obtain ⟨i,hne⟩ := he
  exact Finset.sum_pos' (fun j _ => div_nonneg (mul_self_nonneg _) (mass_pos hr (hp j) (hn j)).le)
    ⟨i,Finset.mem_univ _,div_pos (mul_self_pos.mpr hne) (mass_pos hr (hp i) (hn i))⟩

/-- Propositions 1–2. A nonconstant eigenvalue lies strictly between
zero and one. All eigenvectors at one are scalar matrices. -/
theorem spectrum_control {ρ X : M} (hr : ρ.PosDef) (hx : X.IsHermitian)
    (hX : X ≠ 0) (E : J → M) (hp : ∀ i, (E i).PosSemidef) (hn : ∀ i, E i ≠ 0)
    (hs : ∑ i, E i = 1) (hi : Submodule.span ℂ (Set.range E) = ⊤)
    (hi' : X ∈ Submodule.span ℝ (Set.range E))
    {r : ℝ} (he : frame ρ E X = r • X) :
    0 < r ∧ r ≤ 1 ∧ (r = 1 → ∃ c : ℂ, X = c • (1:M)) ∧ (r ≠ 1 → mass ρ X = 0) := by
  have hf (Y : M) : fisher ρ E Y X = r * metric ρ Y X := by
    rw [← (pairing ρ E Y X).1,he]
    simp [metric,Complex.real_smul]
  have h1 := square_pos hr hx hX
  have h2 := strict_information hr hx hX E hp hn hi'
  obtain ⟨h3,h4⟩ := frame_contraction hr hx E hp hn hs hi
  rw [hf] at h2 h3 h4
  refine ⟨pos_of_mul_pos_left h2 h1.le,(mul_le_mul_iff_left₀ h1).mp (by simpa using h3),
    fun h => h4 (by rw [h,one_mul]),?_⟩
  intro h
  have hz := (pairing ρ E 1 X).2
  rw [hf, ← (pairing ρ E X 1).1,identity_vector hr E hp hn hs] at hz
  simp only [metric,mul_one] at hz
  exact (mul_eq_zero.mp (show (r-1)*mass ρ X = 0 by
    rw [sub_mul,one_mul,sub_eq_zero]; exact hz)).resolve_left (sub_ne_zero.mpr h)

end
end QatlibQuantumMeasurement.Papers.Saini25
