import ShellAnalysis.PasDiscrepancy08
import ShellAnalysis.PasKernel08
import ShellAnalysis.ShiftTransfer08

/-! # Paper 1, §§6–8. From Pascadi's estimate to the sharp coefficient

The derived estimates include the large-conductor discrepancy and both
ranges of the residue count. BandConstruction is still a hypothesis. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem residue_of_pascadi (hs : MultiplicativeLargeSieve) (hp : Pascadi) : ResidueEstimate :=
  residue_of_discrepancy hs (discrepancy_of_pascadi hp)

theorem mixed_moments_of_pascadi (hs : MultiplicativeLargeSieve)
    (hp : Pascadi) : MixedMoments :=
  mixed_moments_of_residue (residue_of_pascadi hs hp)

theorem profile_tail_of_pascadi (hs : MultiplicativeLargeSieve)
    (hp : Pascadi) (hbands : BandConstruction) : ProfileTail :=
  profile_tail_of_residue (residue_of_pascadi hs hp) hbands

/-- Paper 1, Theorem 1 with the explicit coefficient. -/
theorem sharp_mertens_of_pascadi (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hp : Pascadi) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh h21 hB hs (profile_tail_of_pascadi hs hp hbands)

theorem sharp_mertens_of_pascadi_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hp : Pascadi) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_pascadi rh (lemma21_of_zero_formulas rh hc hw) hB hs hp hbands

/-- Corollary B.3 from the same six inputs. -/
theorem sharp_dyadic_of_pascadi (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hp : Pascadi) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh h21 hB hs (profile_tail_of_pascadi hs hp hbands)

end ShellAnalysis.V08
