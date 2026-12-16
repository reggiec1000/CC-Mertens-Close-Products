import ShellAnalysis.Bump
import ShellAnalysis.Rescale
import ShellAnalysis.PrimeMoment

/-! A single absolute constant for all prime moments satisfying the
finite hypotheses. The Fourier majorant is constructed inside the proof. -/

open MeasureTheory Set Shell.Examples

namespace ShellAnalysis

theorem exists_majorant :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 0 < T →
      ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ Majorant μ A T := by
  obtain ⟨A, ha, h⟩ := rescale bump
  refine ⟨A, ha, fun T ht => ?_⟩
  obtain ⟨μ, hμ, hdom, hmass, hs⟩ := h T ht
  exact ⟨μ, hμ, hdom, hmass, hs⟩

/-- Conditional finite form of (3.1). To obtain the asymptotic assertion,
one still needs to construct Band with R bounded uniformly in the stated
ranges. R does not depend on the coefficients of the polynomial. -/
theorem prime_moment_of_band :
    ∃ C : ℝ, 0 < C ∧ ∀ (P r : ℕ) (T R : ℝ), 0 < T → Band P r T R →
    ∀ b : ℕ → ℂ, (∀ p ∈ primes P, ‖b p‖ ≤ 1) →
    (∫ t in Icc T (2*T),
      ‖∑ p ∈ (primes P).toFinset, b p / (p : ℂ) ^ ((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*r)) / T
      ≤ (r.factorial:ℝ) * (C * R / Real.log P)^r := by
  obtain ⟨A, ha, h⟩ := exists_majorant
  refine ⟨12 * max A 1, by positivity, ?_⟩
  intro P r T R ht d b hb
  obtain ⟨μ, hμ, hmaj⟩ := h T ht
  exact prime_moment ha ht hmaj d b hb

end ShellAnalysis
