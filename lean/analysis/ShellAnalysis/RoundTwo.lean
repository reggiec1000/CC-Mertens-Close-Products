import ShellAnalysis.LevelCover
import ShellAnalysis.Prop31

/-!
# Stage 1 of the second Lean round

The two standard estimates at the contour are stated separately. Their
implicit constants may differ. No band, tail, level or cover is an input.
-/
noncomputable section
namespace ShellAnalysis
open Real Set Filter

/-- §6, shifted Perron estimate at half-integers. -/
def ShiftedContour (τ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n : ℝ) + 1/2) →
    |mertens x| ≤ C + verticalCost τ x

/-- §6, reciprocal zeta on the low part of the vertical segment. -/
def LowHeightBound (τ : ℝ) : Prop :=
  ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 (lowHeight x),
    invZeta (shift τ x) t ≤ exp (C * (log x ^ (1/3 : ℝ) * log (log x)))

/-- Common transfer for the endpoint and the strict improvement. -/
theorem mertens_of_covers (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ < 1/4)
    (rh : RiemannHypothesis) (hcontour : ShiftedContour τ) (hlow : LowHeightBound τ)
    (covers : ∀ A : ℝ, 0 < A → ∃ D : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), CoveredBlock A τ D x T) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(1+τ))) := by
  obtain ⟨C₁, h₁⟩ := hcontour
  obtain ⟨C₂, h₂⟩ := hlow
  let C := max 1 (max C₁ C₂)
  have hc : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  have hc₁ : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hc₂ : C₂ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  refine mertens_of_pieces rh τ ht ht' C hc ?_ ?_ covers
  · filter_upwards [h₁] with x hx
    intro hn
    exact (hx hn).trans (add_le_add_left hc₁ _)
  · filter_upwards [h₂, tendsto_log_atTop.eventually_ge_atTop 1] with x hx hL
    intro t h
    have hZ := log_nonneg hL
    have hL' := zero_lt_one.trans_le hL
    exact (hx t h).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hc₂ (by positivity)))

/-- Conditional Theorem 1. The hypotheses h24 and h21 are the analytic
estimates used in §§3–4. Deriving them from GRH and RH is separate. -/
theorem mertens_of_estimates (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1/4)
    (rh : RiemannHypothesis) (h24 : SmoothedCharacterEstimate) (h21 : Lemma21)
    (hcontour : ShiftedContour τ) (hlow : LowHeightBound τ) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(1+τ))) :=
  mertens_of_covers τ ht.le ht' rh hcontour hlow (uniform_covers h24 h21 τ ht ht')

end ShellAnalysis
