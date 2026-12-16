import ShellAnalysis.PrimeVariance08
import ShellAnalysis.TaperTransfer08

/-! # Paper 1, §§6–8. Sharp transfer with the prime variance proved

The finite budgets for the shorter strips are still assumed.
The variance uses the signed coefficients of the gamma taper. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem band_construction_of_short (htap : TaperMajorant)
    (ha : GammaShortBudget) : BandConstruction :=
  band_construction_of_gamma htap gamma_prime_variance ha

theorem profile_tail_of_short (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (ha : GammaShortBudget) : ProfileTail :=
  profile_tail_of_gamma rh hc hw hs hp gamma_prime_variance ha

theorem sharp_mertens_of_short (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_gamma rh hc hw hB hs hp gamma_prime_variance ha

theorem sharp_dyadic_of_short (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi)
    (ha : GammaShortBudget) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_gamma rh hc hw hB hs hp gamma_prime_variance ha

end ShellAnalysis.V08
