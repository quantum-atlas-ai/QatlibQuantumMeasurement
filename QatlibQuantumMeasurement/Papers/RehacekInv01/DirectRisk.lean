module

public import QatlibQuantumMeasurement.Papers.RehacekInv01.MUBInvariance
public import QatlibQuantumMeasurement.Papers.Medlock20.Frequency

/-! ## Direct inversion, Eqs. (6)–(10)

The frequencies sum to one separately in each basis. Cross terms
between different bases therefore vanish for each observed record.
-/

@[expose] public section
namespace QatlibQuantumMeasurement.Papers.RehacekInv01
open Medlock20

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- The squared reconstruction error on one record. -/
theorem direct_square (s : MUBData V) (hv : s.IsValid)
    (e : Fin (s.d+1) → Fin s.d → ℝ) (hz : ∀ a, ∑ j, e a j = 0) :
    let Δ := ∑ a, ∑ j, e a j • s.proj a j
    s.hs Δ Δ = ∑ a, ∑ j, (e a j)^2 := by
  intro Δ
  have he (a j) : s.hs (s.proj a j) Δ = e a j := by
    unfold Δ
    rw [hs_sum_smul₂,Finset.sum_eq_single a]
    · simp [hv.2.2.2.2.1]
    · intro b _ hb
      simp [hv.2.2.2.2.1, Ne.symm hb, ← Finset.sum_mul,hz]
    · simp
  calc
    s.hs Δ Δ = ∑ a, ∑ j, e a j * s.hs Δ (s.proj a j) := hs_sum_smul₂ s Δ e s.proj
    _ = _ := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by
      rw [hv.2.1,he,sq]

/-- Mean risk for N measurements of each complementary observable.
The joint distribution across bases is unrestricted. -/
theorem direct_risk {Ω : Type*} [Fintype Ω] (s : MUBData V) (hv : s.IsValid)
    (w : Ω → ℝ) (hw : ∑ x, w x = 1) {N : ℕ} (hn : 0<N)
    (X : Fin (s.d+1) → Fin N → Ω → Fin s.d)
    (hp : ∀ a, ∑ j, s.prob a j = 1)
    (hm : ∀ a i j, avg w (hit (X a) i j) = s.prob a j)
    (hi : ∀ a i k, i ≠ k → ∀ j l, avg w (fun x => hit (X a) i j x * hit (X a) k l x) =
      s.prob a j * s.prob a l) :
    let Δ (x : Ω) := ∑ a, ∑ j, (count (X a) j x / N - s.prob a j) • s.proj a j
    avg w (fun x => s.hs (Δ x) (Δ x)) = (s.d - s.hs s.rho s.rho) / N := by
  intro Δ
  let e := fun x a j => count (X a) j x / N - s.prob a j
  have he (x a) : ∑ j, e x a j = 0 := by
    simp only [e,Finset.sum_sub_distrib,hp,← Finset.sum_div,count]
    rw [Finset.sum_comm]
    simp [hit,div_self (show (N:ℝ) ≠ 0 by positivity)]
  have hs (x) : s.hs (Δ x) (Δ x) = ∑ a, ∑ j, (e x a j)^2 :=
    direct_square s hv (e x) (he x)
  rw [← total_lack_of_information s hv]
  simp only [avg,hs,Finset.mul_sum,Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  simpa [avg,err,e] using (diagonal_error hw hn (hm a) (hi a) (fun _ => 1) j).2

end QatlibQuantumMeasurement.Papers.RehacekInv01
