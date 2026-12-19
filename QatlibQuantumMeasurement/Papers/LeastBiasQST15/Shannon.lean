module

public import QatlibQuantumMeasurement.Papers.LeastBiasQST15.MissingBasis
import QatlibQuantumMeasurement.Papers.FirstOrder10.LocalUnbiasedBounds
import QatlibQuantumMeasurement.Papers.MaxEntVar13.EigenbasisVQT
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Least bias for unmeasured bases

The entropy comparison and its equality case use the probability
simplex separately in each missing basis. For an inadmissible linear
estimate the direction towards it improves the entropy strictly.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15
noncomputable section
variable {d : ℕ}
local notation "M" => Matrix (Fin d) (Fin d) ℂ
local notation "I" => Fin (d+1)

/-- Equation (2.16) uses only unmeasured settings. -/
@[expose] public def score (E : I → Fin d → M) (S : Finset I) (X : M) : ℝ :=
  ∑ a ∈ Sᶜ, ∑ i, Real.negMulLog (X * E a i).trace.re

private lemma uniform {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hp : ∀ a i, (E a i).PosSemidef) (hd : 0<d) (S : Finset I)
    {X : M} (hx : physical X) :
    score E S X ≤ score E S (projection E S X) ∧
    (score E S (projection E S X) ≤ score E S X → X = projection E S X) := by
  let U := projection E S X
  have hu := (read_projection he hd S X hx.2).2
  have hz (a : I) (ha : a ∈ Sᶜ) :
      (∑ i, Real.negMulLog (X*E a i).trace.re) ≤ ∑ i, Real.negMulLog (U*E a i).trace.re ∧
      ((∑ i, Real.negMulLog (U*E a i).trace.re) ≤ ∑ i, Real.negMulLog (X*E a i).trace.re →
        ∀ i, (X*E a i).trace = (U*E a i).trace) := by
    let p := fun i => (X*E a i).trace.re
    have hv (i : Fin d) := FirstOrder10.trace_mul_posSemidef_re_nonneg hx.1 (hp a i)
    have hh : MaxEntVar13.FitsEigenData ∅ 0 p := by
      refine ⟨fun i => (hv i).1,?_,by simp⟩
      simp only [p,← Complex.re_sum,← trace_sum,← Matrix.mul_sum,(he.basis a).resolution,
        mul_one,hx.2,Complex.one_re]
    have h0 : (∅ : Finset (Fin d))ᶜ.Nonempty :=
      ⟨⟨0,hd⟩,by simp⟩
    have hs := MaxEntVar13.eq22_entropy ∅ h0 0 p hh
    have hr (i : Fin d) : (U*E a i).trace = ↑(MaxEntVar13.eq22Coeffs ∅ (0:Fin d → ℝ) i) := by
      simp [U,hu,mem_compl.mp ha,MaxEntVar13.eq22Coeffs,MaxEntVar13.residualMean]
    simp only [hr,Complex.ofReal_re,Real.negMulLog_eq_neg,Finset.sum_neg_distrib]
    refine ⟨hs.1,fun h i => ?_⟩
    rw [← hs.2 h]
    exact Complex.ext rfl (by simp [(hv i).2])
  have hh := fun a ha => (hz a ha).1
  have hm := sum_le_sum hh
  refine ⟨hm,fun hs => FastSimple19.mutual_complete he hd fun a i => ?_⟩
  by_cases ha : a ∈ S
  · simp [hu,ha]
  · have heq := (sum_eq_sum_iff_of_le hh).mp (hm.antisymm hs) a (mem_compl.mpr ha)
    exact (hz a (mem_compl.mpr ha)).2 heq.ge i

/-- A physical uniform completion is the unique maximizer for its
measured data. -/
public theorem physical_maximum {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hp : ∀ a i, (E a i).PosSemidef) (hd : 0<d) (S : Finset I)
    {X : M} (hx : physical X) (hu : physical (projection E S X)) :
    projection E S (projection E S X) = projection E S X ∧ physical (projection E S X) ∧
    ∀ Y, physical Y → projection E S Y = projection E S X →
      score E S Y ≤ score E S (projection E S X) ∧
      (score E S (projection E S X) ≤ score E S Y → Y = projection E S X) := by
  refine ⟨(projection_laws he hd S X hx.2).1,hu,fun Y hy h => ?_⟩
  rw [← h]
  exact uniform he hp hd S hy

private lemma mix {X Y : M} (hd : 0<d) (hx : X.PosDef) (hy : Y.IsHermitian) :
    ∃ a b : ℝ, 0<a ∧ 0<b ∧ a+b=1 ∧ (a • X + b • Y).PosSemidef := by
  let _ : NeZero d := ⟨hd.ne'⟩
  have hs := isStrictlyPositive_iff_posDef.mpr hx
  obtain ⟨r,hr,hle⟩ := (CFC.exists_pos_algebraMap_le_iff X hs.isSelfAdjoint).2
    (fun _ h => hs.spectrum_pos h)
  let c := ‖Y‖+1
  have hc : 0 < c := by unfold c;positivity
  have hp : 0 ≤ Y + c • (1:M) := by
    have hn := IsSelfAdjoint.neg_algebraMap_norm_le_self Y hy.isSelfAdjoint
    rw [Algebra.algebraMap_eq_smul_one] at hn
    unfold c
    rw [add_smul,one_smul,← add_assoc]
    exact add_nonneg (neg_le_iff_add_nonneg.mp hn) zero_le_one
  rw [Algebra.algebraMap_eq_smul_one] at hle
  let a := c/(r+c)
  let b := r/(r+c)
  have ha : 0<a := by unfold a;positivity
  have hb : 0<b := by unfold b;positivity
  have he : a*r=b*c := by unfold a b;ring
  refine ⟨a,b,ha,hb,?_,?_⟩
  · unfold a b
    rw [← add_div,add_comm c,div_self (by positivity)]
  · have hm := add_nonneg (smul_nonneg ha.le (sub_nonneg.mpr hle)) (smul_nonneg hb.le hp)
    rw [smul_sub,smul_add,smul_smul,smul_smul,he,sub_add_add_cancel] at hm
    exact nonneg_iff_posSemidef.mp hm

/-- If ULIN is unphysical, any physical Shannon maximizer on its
fiber is singular. No differentiability at zero is needed. -/
public theorem boundary {E : I → Fin d → M} (he : FastSimple19.Mutual E)
    (hp : ∀ a i, (E a i).PosSemidef) (hd : 0<d) (S : Finset I)
    {X : M} (hx : physical X) (hu : ¬ physical (projection E S X))
    (hm : ∀ Y, physical Y → projection E S Y = projection E S X → score E S Y ≤ score E S X) :
    ¬ IsUnit X := by
  intro hi
  let U := projection E S X
  have ho := read_projection he hd S X hx.2
  have hs : score E S X < score E S U :=
    lt_of_not_ge fun h => hu (((uniform he hp hd S hx).2 h) ▸ hx)
  have hh : U.IsHermitian := by
    have hr (a : I) (i : Fin d) : star (X*E a i).trace = (X*E a i).trace := by
      apply Complex.ext <;> simp [(FirstOrder10.trace_mul_posSemidef_re_nonneg hx.1 (hp a i)).2]
    have ht (a : I) (i : Fin d) : star (E a i) = E a i := (hp a i).isHermitian
    show star U = U
    simp only [U,projection,star_add,star_sum,star_smul,hr,ht,star_one,
      star_div₀,star_sub,star_natCast]
  obtain ⟨a,b,ha,hb,hab,hpos⟩ := mix hd (hx.1.posDef_iff_isUnit.mpr hi) hh
  let Z := a • X + b • U
  have hz : physical Z := by
    refine ⟨hpos,?_⟩
    simp only [Z,U,trace_add,trace_smul,hx.2,ho.1,← add_smul,hab,one_smul]
  have hr (s : I) (i : Fin d) : (Z * E s i).trace =
      a • (X * E s i).trace + b • (U * E s i).trace := by
    simp only [Z,add_mul,Matrix.smul_mul,trace_add,trace_smul]
  have hproj : projection E S Z = U := by
    apply FastSimple19.mutual_complete he hd
    intro s i
    rw [(read_projection he hd S Z hz.2).2,hr]
    unfold U
    rw [ho.2]
    by_cases h : s ∈ S
    · rw [ite_eq_left h,ite_eq_left h,← add_smul,hab,one_smul]
    · simp [h]
  have hc : a*score E S X + b*score E S U ≤ score E S Z := by
    simp only [score,mul_sum,← sum_add_distrib]
    refine sum_le_sum fun s h => sum_le_sum fun i _ => ?_
    rw [hr,Complex.add_re,Complex.smul_re,Complex.smul_re]
    have hn : 0 ≤ (U*E s i).trace.re := by
      rw [show U = projection E S X from rfl,ho.2,ite_eq_right (mem_compl.mp h)]
      rw [show (d:ℂ)⁻¹ = ↑((d:ℝ)⁻¹) by push_cast;rfl,Complex.ofReal_re]
      positivity
    exact Real.strictConcaveOn_negMulLog.concaveOn.2
      (show 0 ≤ (X*E s i).trace.re from
        (FirstOrder10.trace_mul_posSemidef_re_nonneg hx.1 (hp s i)).1)
      hn ha.le hb.le hab
  have hj := hc.trans (hm Z hz hproj)
  nlinarith [mul_lt_mul_of_pos_left hs hb,congrArg (fun v => v * score E S X) hab]

end
end QatlibQuantumMeasurement.Papers.LeastBiasQST15
