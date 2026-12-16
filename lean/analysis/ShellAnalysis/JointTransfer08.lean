import ShellAnalysis.JointMixed08
import ShellAnalysis.EdgeTransfer08

/-! # Paper 1. Sharp transfer using the single-shift estimate of §6.1

The mixed moments and the tail are derived here. The residue estimate
and the deterministic band construction are still explicit inputs. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem profile_tail_of_residue (hr : ResidueEstimate) (hbands : BandConstruction) :
    ProfileTail :=
  profile_tail_of_bands (mixed_moments_of_residue hr) hbands

/-- Paper 1, Theorem 1 with the explicit coefficient. -/
theorem sharp_mertens_of_residue (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hr : ResidueEstimate) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh h21 hB hs (profile_tail_of_residue hr hbands)

theorem sharp_mertens_of_residue_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hr : ResidueEstimate) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_residue rh (lemma21_of_zero_formulas rh hc hw) hB hs hr hbands

/-- Corollary B.3 from the same six inputs. -/
theorem sharp_dyadic_of_residue (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hr : ResidueEstimate) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh h21 hB hs (profile_tail_of_residue hr hbands)

end ShellAnalysis.V08
