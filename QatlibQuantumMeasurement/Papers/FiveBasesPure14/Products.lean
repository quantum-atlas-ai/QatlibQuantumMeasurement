module

public import QatlibQuantumMeasurement.Papers.FiveBasesPure14.PureStateBases

/-!
# Equation (6) of arXiv:1411.2789v1

Here the data are the products on the left of Eq. (5). The product
solution does not require the printed probability conversion.
-/

namespace QatlibQuantumMeasurement.Papers.FiveBasesPure14

private theorem stride {c lam : ℕ → ℂ} (b m : ℕ)
    (hc : ∀ k, b ≤ k → k < b + 2*m → 2 * c k * star (c (k+1)) = lam k)
    (hn : ∀ k, b ≤ k → k < b + 2*m → c k ≠ 0) :
    c (b+2*m) = c b * ∏ i ∈ Finset.range m, star (lam (b+2*i+1)) / lam (b+2*i) := by
  induction m with
  | zero => simp
  | succ m ih =>
      let k := b + 2*m
      have h₀ := hn k (by omega) (by omega)
      have h₁ := hn (k+1) (by omega) (by omega)
      have ht : c (k+1+1) = c k * (star (lam (k+1)) / lam k) := by
        rw [← hc (k+1) (by omega) (by omega), ← hc k (by omega) (by omega)]
        simp only [star_mul,star_star,star_ofNat]
        have hs : star (c (k+1)) ≠ 0 := by simpa using h₁
        field_simp
      rw [show b + 2 * (m+1) = k + 1 + 1 by omega,ht,Finset.prod_range_succ,← mul_assoc]
      exact congrArg (· * _) (ih (fun i hi _ => hc i hi (by omega))
        (fun i hi _ => hn i hi (by omega)))

/-- Both parities of the closed product formula, under nonvanishing of
only the preceding amplitudes. The case m=0 includes the starting step. -/
public theorem product_eq6 {c lam : ℕ → ℂ} (m : ℕ) (h0 : star (c 0) = c 0)
    (hc : ∀ k, k ≤ 2*m → 2 * c k * star (c (k+1)) = lam k)
    (hn : ∀ k, k ≤ 2*m → c k ≠ 0) :
    c (2*m) = c 0 * (∏ i ∈ Finset.range m, star (lam (2*i+1)) / lam (2*i)) ∧
    c (2*m+1) = star (lam 0) / (2*c 0) *
      (∏ i ∈ Finset.range m, star (lam (2*i+2)) / lam (2*i+1)) := by
  constructor
  · simpa using stride (c := c) (lam := lam) 0 m (fun k _ _ => hc k (by omega))
      (fun k _ _ => hn k (by omega))
  · have h1 : c 1 = star (lam 0) / (2*c 0) := by
      simpa [h0] using eq5_amplitude (hc 0 (by omega)) (hn 0 (by omega))
    have ht := stride (c := c) (lam := lam) 1 m (fun k _ _ => hc k (by omega))
      (fun k _ _ => hn k (by omega))
    rw [h1] at ht
    simpa only [Nat.add_comm 1 (2*_)] using ht

end QatlibQuantumMeasurement.Papers.FiveBasesPure14
