import ShellAnalysis.TaperBands08
import ShellAnalysis.PasTransfer08

/-! # Paper 1, §§6–8. The sharp coefficient via the gamma taper

We use both zero formulas in the sharp result. An inequality for the
untapered polynomial alone would not justify the signed correction. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem profile_tail_of_gamma (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (hv : GammaPrimeVariance) (ha : GammaShortBudget) : ProfileTail :=
  profile_tail_of_pascadi hs hp (band_construction_of_gamma (taper_majorant rh hc hw) hv ha)

/-- Paper 1, Theorem 1. The two paper-specific inputs now concern only
the explicitly weighted primes, including the short-strip budgets. -/
theorem sharp_mertens_of_gamma (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (hv : GammaPrimeVariance) (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh (lemma21_of_zero_formulas rh hc hw) hB hs
    (profile_tail_of_gamma rh hc hw hs hp hv ha)

theorem sharp_dyadic_of_gamma (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (hv : GammaPrimeVariance) (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh (lemma21_of_zero_formulas rh hc hw) hB hs
    (profile_tail_of_gamma rh hc hw hs hp hv ha)

end ShellAnalysis.V08
