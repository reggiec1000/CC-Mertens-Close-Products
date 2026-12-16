import ShellAnalysis.BandWindow08
import ShellAnalysis.BandWeight08
import ShellAnalysis.FourierSum08

/-! # Paper 1, §4.1. Reduction of the integral to the unequal products

The logarithmic frequency test is symmetric. After summing both
orientations, it costs only one reciprocal weight per first tuple.
The parameter P and the gap bound D are both real.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07 MeasureTheory

theorem frequency_pairs {ps : Finset ℕ} {r : ℕ} {T P D : ℝ} {b : ℕ → ℂ}
    (ht : 0 < T) (hD : 0 ≤ D) (hlen : P^r ≤ T * D)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P) (hb : ∀ p ∈ ps, ‖b p‖ ≤ 1) :
    (∑ n ∈ bandProducts ps r, ∑ m ∈ bandProducts ps r,
      if |log (n:ℝ) - log (m:ℝ)| ≤ 1/T then
        ‖bandAmplitude ps r b n‖ * ‖bandAmplitude ps r b m‖ else 0) ≤
      (r.factorial:ℝ) * ((∑ p ∈ ps, 1 / (p:ℝ))^r + nearbyWeight ps r D) := by
  have hu (n : ℕ) (hn : n ∈ bandProducts ps r) : 0 < (n:ℝ) ∧ (n:ℝ) ≤ T*D := by
    obtain ⟨h₁,h₂⟩ := product_bounds hp hn
    exact ⟨h₁,h₂.trans hlen⟩
  rw [← window_sum ps r hD]
  apply sum_pair_mean
  intro n hn m hm
  split
  · next hlog =>
    have hg := product_distance ht (hu n hn) (hu m hm) hlog
    have hg' : |(m:ℝ)-n| ≤ D := (abs_sub_comm _ _).trans_le hg
    simp only [windowCharge, ite_eq_left hg, ite_eq_left hg']
    exact amplitude_pair (fun p h => (hp p h).1) hb hn hm
  · exact div_nonneg (add_nonneg (charge_nonneg _ _ _ _ _) (charge_nonneg _ _ _ _ _))
      (by norm_num)

/-- The complete diagonal plus the remaining unequal-product count.
No restriction of the form P^r ≤ T is used. -/
theorem nearby_moment {μ : Measure ℝ} [IsFiniteMeasure μ] {A T P D : ℝ}
    {ps : Finset ℕ} {r : ℕ} (b : ℕ → ℂ)
    (ha : 0 < A) (ht : 0 < T) (h : Majorant μ A T)
    (hD : 0 ≤ D) (hlen : P^r ≤ T * D)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P) (hb : ∀ p ∈ ps, ‖b p‖ ≤ 1) :
    (∫ t in Set.Icc T (2*T),
      ‖∑ p ∈ ps, b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*r)) / T ≤
      A * ((r.factorial:ℝ) * ((∑ p ∈ ps, 1 / (p:ℝ))^r + nearbyWeight ps r D)) := by
  have he (t : ℝ) :
      ‖∑ p ∈ ps, b p / (p:ℂ)^((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*r) =
      ‖∑ n ∈ bandProducts ps r, bandAmplitude ps r b n * wave n t‖ ^ 2 := by
    rw [Nat.mul_comm 2 r, pow_mul, ← norm_pow,
      band_expansion ps r b t (fun p h => (hp p h).1)]
  simp_rw [he]
  exact (localized_sum _ _ ht h).trans
    (mul_le_mul_of_nonneg_left (frequency_pairs ht hD hlen hp hb) ha.le)

end ShellAnalysis.V08
