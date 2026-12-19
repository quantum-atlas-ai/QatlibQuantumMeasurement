module

public import QatlibQuantumMeasurement.Papers.LeastBiasQST15.MissingBasis
public import QatlibQuantumMeasurement.Papers.IncompVerif12.MlmeVerification

/-!
# Distinguishing the two entropy objectives of Section IV A

An exact qutrit witness with three measured bases suffices for the
non-implication. The spectral comparison uses characteristic polynomials
and logarithms of rationals.
-/

open Matrix Finset
open scoped ComplexOrder

namespace QatlibQuantumMeasurement.Papers.LeastBiasQST15
noncomputable section
local notation "T" => Matrix (Fin 3) (Fin 3) ℂ

private def model (t : ℝ) : T :=
  !![↑t,↑(1/3:ℝ),0; ↑(1/3:ℝ),↑t,0; 0,0,↑(1-(t+t))]
private def eig (t : ℝ) : Fin 3 → ℝ := ![t + 1/3,t - 1/3,1-(t+t)]

private lemma herm (t : ℝ) : (model t).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [model]

private lemma spec (t : ℝ) :
    univ.val.map (herm t).eigenvalues = univ.val.map (eig t) := by
  have hc : (model t).charpoly =
      ∏ i, (Polynomial.X - Polynomial.C (↑(eig t i) : ℂ)) := by
    rw [Matrix.charpoly,Matrix.det_fin_three,Fin.prod_univ_three]
    simp only [charmatrix_apply,model,eig,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Complex.ofReal_add,
      Complex.ofReal_sub,map_add,map_sub]
    norm_num
    ring
  have hr := (herm t).roots_charpoly_eq_eigenvalues
  rw [hc,Polynomial.roots_prod] at hr
  · have hl := congrArg (Multiset.map Complex.re) hr.symm
    simpa [Multiset.map_map,Function.comp_def] using hl
  · simp [Finset.prod_ne_zero_iff,Polynomial.X_sub_C_ne_zero]

private lemma valid (t : ℝ) (ht : 1/3 ≤ t) (hu : t ≤ 1/2) : physical (model t) := by
  constructor
  · rw [(herm t).posSemidef_iff_eigenvalues_nonneg]
    intro i
    have h : (herm t).eigenvalues i ∈ univ.val.map (eig t) := by
      rw [← spec]
      exact Multiset.mem_map.mpr ⟨i,mem_univ i,rfl⟩
    obtain ⟨j,_,he⟩ := Multiset.mem_map.mp h
    change 0 ≤ (herm t).eigenvalues i
    rw [← he]
    fin_cases j <;> simp [eig] <;> linarith
  · simp [Matrix.trace,Fin.sum_univ_three,model]

private lemma entropy (t : ℝ) :
    IncompVerif12.vnEntropy (model t) (herm t) =
      -∑ i, eig t i * Real.log (eig t i) := by
  have hs := congrArg (fun s => (Multiset.map (fun x => x * Real.log x) s).sum) (spec t)
  simpa only [IncompVerif12.vnEntropy,neg_inj,Finset.sum_eq_multiset_sum,
    Multiset.map_map,Function.comp_def] using hs

private lemma compare_entropy :
    IncompVerif12.vnEntropy (model (1/3)) (herm _) <
      IncompVerif12.vnEntropy (model (2/5)) (herm _) := by
  have hh : (11/15:ℝ)^11*(1/15)*(1/5)^3 < (2/3:ℝ)^10*(1/3)^5 := by norm_num
  have h := Real.log_lt_log (by positivity) hh
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at h
  rw [entropy,entropy,Fin.sum_univ_three,Fin.sum_univ_three]
  norm_num [eig] at h ⊢
  linarith

/-- For any complete qutrit MUB in coordinates of the unmeasured basis,
a physical ULIN estimate can have strictly smaller von Neumann entropy
than another physical completion of precisely the same data. -/
public theorem entropy_gap {E : Fin (3+1) → Fin 3 → T} (he : FastSimple19.Mutual E)
    (a : Fin (3+1)) (ha : ∀ i, E a i = single i i 1) :
    ∃ X Y : T, ∃ hx : physical X, ∃ hy : physical Y,
      projection E (univ.erase a) X = X ∧ projection E (univ.erase a) Y = X ∧
      IncompVerif12.vnEntropy X hx.1.isHermitian < IncompVerif12.vnEntropy Y hy.1.isHermitian := by
  have h1 := valid (1/3) le_rfl (by norm_num)
  have h2 := valid (2/5) (by norm_num) (by norm_num)
  have h (t : ℝ) (ht : physical (model t)) :
      projection E (univ.erase a) (model t) = model (1/3) := by
    ext i j
    rw [omit_one he (by decide) a ha _ ht.2]
    fin_cases i <;> fin_cases j <;> norm_num [model]
  exact ⟨_,_,h1,h2,h _ h1,h _ h2,compare_entropy⟩

end
end QatlibQuantumMeasurement.Papers.LeastBiasQST15
