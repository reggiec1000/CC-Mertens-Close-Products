import ShellAnalysis.Coefficient
import ShellAnalysis.MertensResults

/-!
# Paper v0.5, Theorem 1 and Corollary 1

The input ZetaMajorant is only the explicit-formula inequality of Lemma 2.1.
The coefficient estimate, including the large-shift regime, is proved.
Neither theorem takes a cover, a moment estimate or a contour assumption.
-/
noncomputable section
namespace ShellAnalysis
open Real Filter

/-- The prime-power majorant of Lemma 2.1, with the shift absorbed into
the displayed coefficient series in MajorantData. No bound on these
coefficients is assumed here. -/
def ZetaMajorant : Prop :=
  ∃ C t₀ : ℝ, ∀ t α a : ℝ, t₀ ≤ t → 0 < α → α ≤ 1 →
    2*π ≤ a → a ≤ (log t)^(2/3 : ℝ) → log (1/α) ≤ 10*a →
    zetaLog (1/2+α) t ≤
      (primePoly a (explicitPrime α a) t + powerTail α a t).re +
      log (t/(2*π)) / a * log (1/(1-exp (-(α*a)))) + C

theorem ZetaMajorant.lemma21 (h : ZetaMajorant) : Lemma21 := by
  obtain ⟨C,t₀,hC⟩ := h
  refine ⟨max C 5, t₀, lt_of_lt_of_le (by norm_num : (0:ℝ)<5) (le_max_right _ _), ?_⟩
  intro t α a ht hα hα' ha ha' hlg
  refine ⟨?_, (hC t α a ht hα hα' ha ha' hlg).trans (add_le_add le_rfl (le_max_left _ _))⟩
  have ha₀ := lt_of_lt_of_le (show 0 < 2*π by positivity) ha
  intro p hp b hb hz y
  have hy : 0 ≤ y := div_nonneg
    (mul_nonneg (Nat.cast_nonneg _) (log_natCast_nonneg _)) ha₀.le
  have hy' : 0 ≤ 1-y := sub_nonneg.mpr ((div_le_one ha₀).mpr hz)
  exact (coefficient_bound hα ha₀ p hp b hb hz).trans
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (le_max_right C 5) (Nat.cast_nonneg _)) (by positivity))

/-- Conditional form of v0.5 Theorem 1. -/
theorem theorem1 (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1/4)
    (rh : RiemannHypothesis) (h24 : SmoothedCharacterEstimate) (h21 : ZetaMajorant) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(1+τ))) :=
  mertens_of_lemmas τ ht ht' rh h24 h21.lemma21

/-- Conditional form of v0.5 Corollary 1. No character estimate is used. -/
theorem corollary1 (rh : RiemannHypothesis) (h21 : ZetaMajorant) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / log (log x))) :=
  mertens_ordinary rh h21.lemma21

end ShellAnalysis
