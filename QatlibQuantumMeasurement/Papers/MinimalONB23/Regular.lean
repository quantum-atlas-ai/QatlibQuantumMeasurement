module

public import QatlibQuantumMeasurement.Papers.MinimalONB23.TreeRecovery
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Group.Measure

/-!
# The exceptional set of §2.3 and Appendix A

A nonparallel pair of measured phases works simultaneously at all
nodes outside a null set. Each determinant is real analytic and we
exhibit a witness for each node. No converse to orthogonality of a
pair of nonzero vectors is needed.
-/

open MeasureTheory MeasureTheory.Measure Filter Complex

namespace QatlibQuantumMeasurement.Papers.MinimalONB23.Tree

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [IsAddHaarMeasure μ] [SFinite μ]

private lemma shift_zeros (f : E → ℝ) (hf : ∀ x, AnalyticAt ℝ f x) (v : E) :
    ∀ᵐ (g : E) ∂μ, f g = 0 → f (v + g) = 0 := by
  let P := fun (t : ℝ) (g : E) => f (t • v + g) = 0 → f (v + (t • v + g)) = 0
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP : MeasurableSet {x : ℝ × E | P x.1 x.2} := by
    have hu : Continuous (fun x : ℝ × E => x.1 • v + x.2) :=
      (continuous_fst.smul continuous_const).add continuous_snd
    exact (measurableSet_eq_fun (hc.comp hu).measurable measurable_const).imp
      (measurableSet_eq_fun (hc.comp (continuous_const.add hu)).measurable measurable_const)
  have ht : ∀ᵐ t ∂volume, ∀ᵐ (g : E) ∂μ, P t g := by
    rw [ae_ae_comm hP]
    refine ae_of_all _ fun g => ?_
    have ha : AnalyticOnNhd ℝ (fun t : ℝ => f (t • v + g)) Set.univ :=
      fun t _ => (hf _).comp ((analyticAt_id.smul (analyticAt_const (v := v))).add
        (analyticAt_const (v := g)))
    rcases ha.eqOn_zero_or_eventually_ne_zero_of_preconnected isPreconnected_univ with hz | hn
    · refine ae_of_all _ fun t _ => ?_
      simpa only [add_smul, one_smul, add_assoc, Pi.zero_apply] using hz (Set.mem_univ (1 + t))
    · have hn' := hn.filter_mono
        (ae_restrict_le_codiscreteWithin (μ := volume) MeasurableSet.univ)
      rw [Measure.restrict_univ] at hn'
      exact hn'.mono fun _ h hzero => (h hzero).elim
  obtain ⟨t,ht⟩ := ht.exists
  exact (eventually_add_left_iff μ (t • v) (p := fun g => f g = 0 → f (v + g) = 0)).mp ht

private lemma nonzero_ae (f : E → ℝ) (hf : ∀ x, AnalyticAt ℝ f x)
    (v : E) (hv : f v ≠ 0) : ∀ᵐ (g : E) ∂μ, f g ≠ 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hf x).continuousAt
  have hP : MeasurableSet {x : E × E | f x.2 = 0 → f (x.1 + x.2) = 0} :=
    (measurableSet_eq_fun (hc.comp continuous_snd).measurable measurable_const).imp
      (measurableSet_eq_fun (hc.comp (continuous_fst.add continuous_snd)).measurable
        measurable_const)
  have hh : ∀ᵐ (u : E) ∂μ, ∀ᵐ (g : E) ∂μ, f g = 0 → f (u + g) = 0 :=
    ae_of_all _ fun u => shift_zeros μ f hf u
  rw [ae_ae_comm hP] at hh
  filter_upwards [hh] with g hg
  intro hz
  have hall : (fun u : E => f (u + g)) = fun _ => (0 : ℝ) :=
    ((hc.comp (continuous_id.add continuous_const)).ae_eq_iff_eq
      μ continuous_const).mp (hg.mono fun _ hu => hu hz)
  apply hv
  simpa using congrFun hall (v - g)

end

variable {ι : Type*}
local notation "V" => ι → ℂ

private lemma unit_carry (t : Tree ι) (h : t.leaves.Nodup) :
    ∃ x : V, ∀ p, t.carry p x = 1 := by
  classical
  induction t with
  | tip i => exact ⟨fun _ => 1,fun _ => rfl⟩
  | join l r hl _ =>
    obtain ⟨hl',_,hd⟩ := List.nodup_append.mp h
    obtain ⟨x,hx⟩ := hl hl'
    let s := (Real.sqrt 2 : ℂ)
    let y := fun i => if i ∈ l.leaves then s * x i else 0
    refine ⟨y,fun p => ?_⟩
    have h1 := l.carry_scale p x y s (by intro i hi; simp [y,hi])
    have h2 := r.carry_scale p x y 0 (by
      intro i hi
      have hi' : i ∉ l.leaves := fun he => hd i he i hi rfl
      simp [y,hi'])
    rw [carry,h1,h2,hx]
    have hs : s ≠ 0 := ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by norm_num)).ne'
    simp [← show s = (Real.sqrt 2:ℂ) from rfl,hs]

private lemma test_witness (l r : Tree ι) (p q : Setting)
    (h : (l.leaves ++ r.leaves).Nodup) (hp : (p.z * star q.z).im ≠ 0) :
    ∃ x : V, (l.gamma r p x * star (l.gamma r q x)).im ≠ 0 := by
  classical
  obtain ⟨hl,hr,hd⟩ := List.nodup_append.mp h
  obtain ⟨x,hx⟩ := l.unit_carry hl
  obtain ⟨y,hy⟩ := r.unit_carry hr
  let u := fun i => if i ∈ l.leaves then x i else y i
  have he (a : Setting) : l.gamma r a u = a.z := by
    have h1 := l.carry_scale a x u 1 (by intro i hi; simp [u,hi])
    have h2 := r.carry_scale a y u 1 (by
      intro i hi
      have hi' : i ∉ l.leaves := fun he => hd i he i hi rfl
      simp [u,hi'])
    simp [gamma,h1,h2,hx,hy]
  exact ⟨u,by rwa [he,he]⟩

variable [Fintype ι]

private lemma analytic_carry (t : Tree ι) (p : Setting) (x : V) :
    AnalyticAt ℝ (fun y => t.carry p y) x := by
  induction t with
  | tip i => exact (ContinuousLinearMap.proj (R:=ℝ) (φ:=fun _ : ι => ℂ) i).analyticAt x
  | join l r hl hr =>
    exact (hl.sub ((analyticAt_const (v:=p.w)).mul hr)).div_const

private lemma analytic_gamma (l r : Tree ι) (p : Setting) (x : V) :
    AnalyticAt ℝ (fun y => l.gamma r p y) x :=
  ((conjCLE.analyticAt _).comp (l.analytic_carry p x)).mul
    ((analyticAt_const (v:=p.z)).mul (r.analytic_carry p x))

private lemma analytic_det (l r : Tree ι) (p q : Setting) (x : V) :
    AnalyticAt ℝ (fun y => (l.gamma r p y * star (l.gamma r q y)).im) x :=
  (imCLM.analyticAt _).comp ((l.analytic_gamma r p x).mul
    ((conjCLE.analyticAt _).comp (l.analytic_gamma r q x)))

private lemma regular_open (t : Tree ι) (p q : Setting) :
    IsOpen {x : V | t.regular p q x} := by
  induction t with
  | tip i => exact isOpen_univ
  | join l r hl hr =>
    exact hl.inter (hr.inter (isOpen_ne_fun
      (continuous_iff_continuousAt.mpr fun x => (l.analytic_det r p q x).continuousAt)
      continuous_const))

omit [Fintype ι] in
private lemma regular_unscale (t : Tree ι) (p q : Setting) (x : V) (c : ℝ)
    (h : t.regular p q (c • x)) : t.regular p q x := by
  induction t with
  | tip => trivial
  | join l r hl hr =>
    rw [regular] at h
    refine ⟨hl h.1,hr h.2.1,fun he => h.2.2 ?_⟩
    have hs (s : Tree ι) (a : Setting) : s.carry a (c • x) = (c:ℂ)*s.carry a x :=
      s.carry_scale a x _ _ (fun i _ => by simp [real_smul])
    have hg (a : Setting) : l.gamma r a (c • x) = ((c^2:ℝ):ℂ)*l.gamma r a x := by
      simp only [gamma,hs,star_mul,star_def,conj_ofReal,ofReal_pow]
      ring
    rw [hg,hg,star_mul,show star ((c^2:ℝ):ℂ) = ((c^2:ℝ):ℂ) by simp,
      show ∀ a b : ℂ, ((c^2:ℝ):ℂ)*a*(b*((c^2:ℝ):ℂ)) = ((c^4:ℝ):ℂ)*(a*b) by
        intros; push_cast; ring,mul_im,ofReal_im,he]
    ring

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  (μ : Measure E) [IsAddHaarMeasure μ] [SFinite μ]
  (e : E ≃L[ℝ] (ι → ℂ))

private theorem ae_regular (t : Tree ι) (p q : Setting) (h : t.leaves.Nodup)
    (hp : (p.z * star q.z).im ≠ 0) : ∀ᵐ x ∂μ, t.regular p q (e x) := by
  induction t with
  | tip i => exact ae_of_all _ fun _ => trivial
  | join l r hl hr =>
    obtain ⟨v,hv⟩ := l.test_witness r p q h hp
    obtain ⟨hl',hr',_⟩ := List.nodup_append.mp h
    have he := nonzero_ae μ (fun x => (l.gamma r p (e x) * star (l.gamma r q (e x))).im)
      (fun x => (l.analytic_det r p q _).comp (e.analyticAt x)) (e.symm v) (by simpa using hv)
    filter_upwards [hl hl',hr hr',he] with x hx hy hz
    exact ⟨hx,hy,hz⟩

open scoped Pointwise

/-- Appendix A, with unit normalization. Use the coordinate isomorphism
of a complex orthonormal basis, viewed as a real-linear map. Every
input outside a surface-null set is determined up to global phase. -/
public theorem sphere_reconstruction (t : Tree ι) (p q : Setting)
    (h : t.leaves.Nodup) (hall : ∀ i, i ∈ t.leaves) (hp : (p.z * star q.z).im ≠ 0) :
    ∀ᵐ (x : Metric.sphere (0 : E) 1) ∂μ.toSphere, ∀ y : V, t.same p q (e x) y →
      ∃ a : ℂ, normSq a = 1 ∧ ∀ i, y i = a*(e x) i := by
  have hr : ∀ᵐ (x : Metric.sphere (0 : E) 1) ∂μ.toSphere, t.regular p q (e x) := by
    have hm : MeasurableSet {x : Metric.sphere (0 : E) 1 | ¬ t.regular p q (e x)} :=
      ((t.regular_open p q).preimage (e.continuous.comp continuous_subtype_val)).measurableSet.compl
    rw [ae_iff, μ.toSphere_apply' hm]
    have he := ae_iff.mp (t.ae_regular μ e p q h hp)
    suffices hzero : μ (Set.Ioo (0:ℝ) 1 • (Subtype.val ''
        {x : Metric.sphere (0 : E) 1 | ¬ t.regular p q (e x)})) = 0 by
      rw [hzero,mul_zero]
    refine measure_mono_null ?_ he
    rintro _ ⟨c,_,_,⟨x,hx,rfl⟩,rfl⟩
    change ¬ t.regular p q (e (c • (x:E)))
    rw [map_smul]
    exact fun hc => hx (t.regular_unscale p q _ _ hc)
  filter_upwards [hr] with x hx
  intro y hy
  obtain ⟨a,ha,he⟩ := t.reconstruct p q (e x) y hx hy
  exact ⟨a,ha,fun i => he i (hall i)⟩

end QatlibQuantumMeasurement.Papers.MinimalONB23.Tree
