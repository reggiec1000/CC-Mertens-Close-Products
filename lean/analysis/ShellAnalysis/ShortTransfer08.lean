import ShellAnalysis.ShortBudget08
import ShellAnalysis.PrimeTransfer08

/-! # Paper 1, Theorem 1 and Corollary B.3

All six hypotheses are explicit. The two analytic estimates for sums
over zeros are used for the ordinary majorant and its signed correction.
The proof assumes no prime-band variance, short-strip budget, tail
estimate or moment estimate from either paper. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem band_construction_of_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) : BandConstruction :=
  band_construction_of_short (taper_majorant rh hc hw) gamma_short_budget

theorem profile_tail_of_external (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi) : ProfileTail :=
  profile_tail_of_short rh hc hw hs hp gamma_short_budget

/-- Paper 1, Theorem 1, with arbitrarily small positive slack. -/
theorem sharp_mertens_of_external (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_short rh hc hw hB hs hp gamma_short_budget

/-- A numerical coefficient valid for sufficiently large x. This does
not give a numerical threshold for x. -/
theorem sharp_mertens_decimal (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (3.72945315 * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  have h := sharp_mertens_of_external rh hc hw hB hs hp _ (sub_pos.mpr cStar_bounds.2)
  rwa [show cStar + (3.72945315-cStar) = 3.72945315 by ring] at h

/-- Paper 1, Corollary B.3, with exactly the same hypotheses. -/
theorem sharp_dyadic_of_external (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_short rh hc hw hB hs hp gamma_short_budget

end ShellAnalysis.V08
