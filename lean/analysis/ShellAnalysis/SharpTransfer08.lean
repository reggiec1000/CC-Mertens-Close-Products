import ShellAnalysis.SharpPerron08
import ShellAnalysis.SharpChoice08
import ShellAnalysis.MajorantTransfer08

/-! # Paper 1, §8.2. The sharp bound from the first moment

SharpFirstMoment is the input at this stage. SharpProfile08 derives
it from the compact tail for §8.3 and the ordinary estimates.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

/-- Theorem 1 with its specified coefficient, conditional on the
uniform first moment and the two contour inputs. -/
theorem sharp_mertens_of_moment (rh : RiemannHypothesis) (h21 : Lemma21)
    (hm : SharpFirstMoment) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) := by
  intro ε he
  obtain ⟨b,η,hb,hb',hη,hη',hcost⟩ := sharp_choice he
  let ω := 2 * gammaVariance * exp (gammaCost-1) / η
  have hw : 0 < ω := by unfold ω; rw [gamma_variance]; positivity
  have hslack : 0 < cStar + ε - (1/b + ω*b) := sub_pos.mpr hcost
  have h := sharp_perron rh h21 hb hb' hw (hm b η hb hb' hη hη') _ hslack
  rw [show 1/b + ω*b + (cStar+ε - (1/b + ω*b)) = cStar+ε by ring] at h
  unfold scale at h
  rwa [show (3/2:ℝ) = 1+1/2 by norm_num]

/-- With the majorant deduced by the Fourier argument of Appendix A.1. -/
theorem sharp_mertens_of_zero_formulas (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hm : SharpFirstMoment) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_moment rh (lemma21_of_zero_formulas rh hc hw) hm

/-- Corollary B.3 under the same inputs, with no separate Mertens hypothesis. -/
theorem sharp_dyadic_of_moment (rh : RiemannHypothesis) (h21 : Lemma21)
    (hm : SharpFirstMoment) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  shell_corollary (sharp_mertens_of_moment rh h21 hm)

end ShellAnalysis.V08
