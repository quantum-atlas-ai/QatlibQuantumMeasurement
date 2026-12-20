module

public import QatlibQuantumMeasurement.Papers.JointMeas18.JointEstimation
public import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
import Mathlib.Tactic.FinCases

/-!
# The physical feasible set in Section V

The linear constraints can be compressed by taking a basis of their
span. A boundary state may be uniquely determined without that span
being the entire observable space.
-/

open Matrix Finset
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace QatlibQuantumMeasurement.Papers.JointMeas18

variable {n β : Type*} [Fintype n]
local notation "M" => Matrix n n ℂ

/-- Equation (18), for any operator in the measurement span. -/
public theorem known {F : β → M} {X Y : M} (h : indistinguishable F X Y) (O : M)
    (ho : O ∈ Submodule.span ℂ (Set.range F)) : bornProb O X = bornProb O Y := by
  induction ho using Submodule.span_induction with
  | mem x hx => obtain ⟨i,rfl⟩ := hx;exact h i
  | zero => simp [bornProb]
  | add A B _ _ ha hb => rw [bornProb_add_meas,bornProb_add_meas,ha,hb]
  | smul a A _ h => rw [bornProb_smul_meas,bornProb_smul_meas,h]

/-- Replacing all measurement rows by at most d² independent rows
leaves exactly the same feasible set in (17). -/
public theorem reduce_rows (F : β → M) :
    ∃ (ι : Type) (_ : Fintype ι) (a : ι → β), Fintype.card ι ≤ (Fintype.card n)^2 ∧
      LinearIndependent ℂ (F ∘ a) ∧ ∀ X, compatibleSet (F ∘ a) X = compatibleSet F X := by
  obtain ⟨s,hs,he,hi⟩ := exists_linearIndependent ℂ (Set.range F)
  have h (x : s) : ∃ i, F i=x.val := hs x.property
  choose a ha using h
  have hh : F ∘ a = (Subtype.val : s → M) := funext ha
  have : Finite s := hi.finite
  let _ := Fintype.ofFinite s
  let e := (Fintype.equivFin s).symm
  refine ⟨Fin (Fintype.card s),inferInstance,a ∘ e,?_,?_,?_⟩
  · simpa [Module.finrank_matrix,pow_two] using hi.fintype_card_le_finrank
  · change LinearIndependent ℂ ((F ∘ a) ∘ e)
    rw [hh]
    exact hi.comp _ e.injective
  · intro X
    ext Y
    constructor
    · intro hu i
      have hr : Set.range (F ∘ a ∘ e) = s := by
        change Set.range ((F ∘ a) ∘ e) = s
        rw [hh,Function.Surjective.range_comp e.surjective,Subtype.range_val]
      exact known hu _ (by rw [hr,he];exact Submodule.subset_span ⟨i,rfl⟩)
    · exact fun hu i => hu (a (e i))

/-- Both SDP endpoints over the physical set (17) are attained. -/
public theorem attained_bounds [DecidableEq n] [Nonempty n] (F : β → M)
    (O : M) {X : M} (hx : isDensity X) :
    let S := {Y | isDensity Y ∧ indistinguishable F X Y}
    ∃ L ∈ S, ∃ U ∈ S, ∀ Y ∈ S, (bornProb O L).re ≤ (bornProb O Y).re ∧
      (bornProb O Y).re ≤ (bornProb O U).re := by
  intro S
  have hd : IsClosed {Y : M | isDensity Y} := by
    have h : IsClosed {Y : M | Y.PosSemidef} := by
      simp only [← nonneg_iff_posSemidef]
      exact isClosed_le continuous_const continuous_id
    exact h.inter (isClosed_eq (show Continuous (fun Y : M => Y.trace) by
      simp only [Matrix.trace,diag_apply];fun_prop) continuous_const)
  have he : IsClosed {Y : M | indistinguishable F X Y} := by
    simp only [indistinguishable,Set.ofPred_forall]
    refine isClosed_iInter fun i => isClosed_eq continuous_const ?_
    change Continuous (fun Y : M => bornProb (F i) Y)
    simp only [bornProb,Matrix.trace,diag_apply];fun_prop
  have hc : IsCompact S := by
    refine (isCompact_closedBall (0:M) 1).of_isClosed_subset (hd.inter he) ?_
    rintro Y ⟨⟨hp,ht⟩,_⟩
    have hn := CStarAlgebra.norm_mem_spectrum_of_nonneg Y (nonneg_iff_posSemidef.mpr hp)
    rw [hp.isHermitian.spectrum_real_eq_range_eigenvalues] at hn
    obtain ⟨i,hi⟩ := hn
    rw [Metric.mem_closedBall,dist_zero_right,← hi]
    have hs : ∑ j, hp.isHermitian.eigenvalues j = 1 := by
      have h := hp.isHermitian.trace_eq_sum_eigenvalues
      apply Complex.ofReal_injective
      simpa [ht,Complex.ofReal_sum] using h.symm
    exact (single_le_sum (fun j _ => hp.eigenvalues_nonneg j) (mem_univ i)).trans_eq hs
  have hn : S.Nonempty := ⟨X,hx,fun _ => rfl⟩
  have ho : Continuous (fun Y : M => (bornProb O Y).re) := by
    simp only [bornProb,Matrix.trace,diag_apply];fun_prop
  obtain ⟨L,hl,hmin⟩ := hc.exists_isMinOn hn ho.continuousOn
  obtain ⟨U,hu,hmax⟩ := hc.exists_isMaxOn hn ho.continuousOn
  exact ⟨L,hl,U,hu,fun _ h => ⟨hmin h,hmax h⟩⟩

local notation "T" => Matrix (Fin 2) (Fin 2) ℂ

/-- At the pure computational state an incomplete POVM can have a
singleton fiber. Pauli X then has a fixed expectation without being
in the complex span of the effects. -/
public theorem outside_span :
    ∃ F : Fin 2 → T, ∃ X O : T, isPOVM F ∧ isDensity X ∧ O.IsHermitian ∧
      O ∉ Submodule.span ℂ (Set.range F) ∧
      ∀ Y : T, isDensity Y → indistinguishable F X Y → Y=X := by
  let F (i : Fin 2) : T := single i i 1
  let O : T := single 0 1 1 + single 1 0 1
  have hf (i : Fin 2) : (F i).PosSemidef := by
    have h : (F i) = vecMulVec (Pi.single i 1) (star (Pi.single i 1)) := by
      ext a b
      simp [F,vecMulVec_apply,Matrix.single_apply,Pi.single_apply,eq_comm (a:=i),ite_and]
      split_ifs <;> rfl
    rw [h];exact posSemidef_vecMulVec_self_star _
  refine ⟨F,F 0,O,⟨hf,?_⟩,⟨hf 0,by simp [F]⟩,?_,?_,?_⟩
  · ext i j;fin_cases i <;> fin_cases j <;>
      simp [F,Fin.sum_univ_two]
  · rw [IsHermitian];simp [O,add_comm]
  · intro ho
    have hz (B : T) (hb : B ∈ Submodule.span ℂ (Set.range F)) : B 0 1 = 0 := by
      induction hb using Submodule.span_induction with
      | mem B h =>
        obtain ⟨i,rfl⟩ := h
        fin_cases i <;> simp [F]
      | zero => rfl
      | add _ _ _ _ h h' => simp [h,h']
      | smul _ _ _ h => simp [h]
    simpa [O,Matrix.single_apply] using hz O ho
  · intro Y hy h
    have hh (i : Fin 2) : Y i i = F 0 i i := by
      have ht := h i
      simpa [bornProb,F,trace_single_mul] using ht.symm
    have hc : Y *ᵥ Pi.single 1 1 = 0 := by
      apply hy.1.dotProduct_mulVec_zero_iff.mp
      simp [hh,F]
    have he : Y 0 1 = 0 := by simpa using congrFun hc 0
    have he' : Y 1 0 = 0 := by rw [← hy.1.isHermitian.apply,he,star_zero]
    ext i j;fin_cases i <;> fin_cases j <;> first | exact hh _ | simp [he,he',F]

end QatlibQuantumMeasurement.Papers.JointMeas18
