import ShellAnalysis.Contour

/-!
# Main conditional results after discharging both §6 inputs

The two estimates below use the same Möbius sum. Only the first calls for
the smoothed character estimate. The second is obtained independently of
the long moments, without taking a limit in τ.
-/
noncomputable section
namespace ShellAnalysis
open Real Set Filter

/-- The strict improvement, conditional on RH and the two precise
estimates of Lemmas 2.4 and 2.1. -/
theorem mertens_of_lemmas (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1/4)
    (rh : RiemannHypothesis) (h24 : SmoothedCharacterEstimate) (h21 : Lemma21) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / (log (log x))^(1+τ))) :=
  mertens_of_estimates τ ht ht' rh h24 h21
    (shifted_contour rh h21 τ ht.le (by linarith)) (low_height_of_rh rh τ ht.le (by linarith))

/-- The first rate of (4.1) at every level and the terminal pointwise bound.
At τ = 0 the rates agree by rawRate_zero. -/
theorem ordinary_tails (h21 : Lemma21) :
    ∃ D : ℝ, ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2), RawTail 0 D x T := by
  obtain ⟨A, ha, h⟩ := exists_majorant
  obtain ⟨D, hD⟩ := ordinary_covers h21 A ha
  refine ⟨D, ?_⟩
  filter_upwards [hD] with x hx
  intro T ht
  have hT : 0 < T := (exp_pos _).trans_le ht.1
  obtain ⟨μ, hμ, hm⟩ := h T hT
  exact raw_of_cover ha hT hm (hx T ht)

/-- The endpoint bound using RH and Lemma 2.1 alone. The remaining
formalization step for this result is to prove Lemma 2.1 from RH. -/
theorem mertens_ordinary (rh : RiemannHypothesis) (h21 : Lemma21) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / log (log x))) :=
  mertens_of_ordinary_estimates rh h21 (shifted_contour rh h21 0 le_rfl (by norm_num))
    (low_height_of_rh rh 0 le_rfl (by norm_num))

end ShellAnalysis
