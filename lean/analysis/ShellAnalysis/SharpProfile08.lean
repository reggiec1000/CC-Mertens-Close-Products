import ShellAnalysis.SharpFirst08
import ShellAnalysis.SharpTransfer08
import ShellAnalysis.TheoremTwo08

/-! # Paper 1. Applying §8.1(ii) to the profile of §8.3

The only additional hypothesis over the order proof is ProfileTail.
EdgeTransfer08 supplies it from the mixed moments and the band construction. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem sharp_moment_of_profile (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hls : MultiplicativeLargeSieve) (hp : ProfileTail) :
    SharpFirstMoment := by
  intro b η hb hb' hη hη'
  exact first_moment_of_edge rh h21 (theorem2 hB hls).longMoments hb
    (by rw [gamma_cost]; norm_num) (by rw [gamma_variance]; norm_num) hη
    (hp b η hb hb' hη hη')

/-- Theorem 1. Includes the first-moment deduction. -/
theorem sharp_mertens_of_profile (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hls : MultiplicativeLargeSieve) (hp : ProfileTail) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_moment rh h21 (sharp_moment_of_profile rh h21 hB hls hp)

/-- Replace Lemma 2.1 with the two explicit zero estimates of Appendix A.1. -/
theorem sharp_mertens_of_profile_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hls : MultiplicativeLargeSieve) (hp : ProfileTail) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh (lemma21_of_zero_formulas rh hc hw) hB hls hp

/-- Corollary B.3 under the same hypotheses as Theorem 1. -/
theorem sharp_dyadic_of_profile (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hls : MultiplicativeLargeSieve) (hp : ProfileTail) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_moment rh h21 (sharp_moment_of_profile rh h21 hB hls hp)

end ShellAnalysis.V08
