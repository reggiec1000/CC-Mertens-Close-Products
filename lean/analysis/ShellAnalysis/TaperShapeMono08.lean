import ShellAnalysis.TaperShape08
import Mathlib.MeasureTheory.Group.Integral

/-! # Paper 1, Appendix A.2. Monotonicity under convolution

For s ≤ t reflect x in the midpoint of s and t. In the sum of the
two integrands, the larger of the two taper values always pairs with
the larger of the two translated values for s. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

private theorem taper_reflection (hf : IsTaper f) {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (x : ℝ) :
    f x * f (t-x) + f (s+t-x) * f (t-(s+t-x)) ≤
      f x * f (s-x) + f (s+t-x) * f (s-(s+t-x)) := by
  have h₁ := add_nonneg hs (hs.trans hst)
  have h₂ := sub_nonneg.mpr hst
  rw [show t-(s+t-x) = -(s-x) by ring,show s-(s+t-x) = -(t-x) by ring,
    hf.even,hf.even]
  rcases le_total (2*x) (s+t) with hl|hr
  · have h := sub_nonneg.mpr hl
    have ha := hf.radial x (s+t-x)
      (sq_le_sq.mp (by linarith only [mul_nonneg h₁ h]))
    have hb := hf.radial (s-x) (t-x)
      (sq_le_sq.mp (by linarith only [mul_nonneg h₂ h]))
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  · have h := sub_nonneg.mpr hr
    have ha := hf.radial (s+t-x) x
      (sq_le_sq.mp (by linarith only [mul_nonneg h₁ h]))
    have hb := hf.radial (t-x) (s-x)
      (sq_le_sq.mp (by linarith only [mul_nonneg h₂ h]))
    linarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

theorem IsTaper.auto_mono (hf : IsTaper f) : AntitoneOn (taperAuto f) (Icc 0 1) := by
  intro s hs t _ hst
  have hi (u : ℝ) := hf.auto_integrable u
  have hr (u : ℝ) := (hi u).comp_sub_left (s+t)
  have h := integral_mono ((hi t).add (hr t)) ((hi s).add (hr s))
    (taper_reflection hf hs.1 hst)
  rw [integral_add' (hi t) (hr t),integral_add' (hi s) (hr s),
    integral_sub_left_eq_self (fun x => f x * f (t-x)) volume (s+t),
    integral_sub_left_eq_self (fun x => f x * f (s-x)) volume (s+t)] at h
  unfold taperAuto
  linarith only [h]

end ShellAnalysis.V08
