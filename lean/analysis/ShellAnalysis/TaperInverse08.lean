import ShellAnalysis.TaperInvPair08
import ShellAnalysis.TaperShape08

/-! # Appendix A.2. Inverse transform of the scaled taper

The factors of two come from the two halves of the support and the
full kernel in the zero comparison. The scale a cancels exactly.
-/
noncomputable section
namespace ShellAnalysis.V08
open MeasureTheory Set Real

private theorem taper_half {f : ℝ → ℝ} (hf : IsTaper f) (u : ℝ) :
    2 * (∫ y in (0:ℝ)..1, taperAuto f y * cos (u*y)) = (taperCos f u)^2 := by
  let g (y : ℝ) := taperAuto f y * cos (u*y)
  have hg : Continuous g := hf.auto_cont.mul (by fun_prop : Continuous (fun y : ℝ => cos (u*y)))
  have he (y : ℝ) : g (-y) = g y := by simp only [g,hf.auto_even,mul_neg,cos_neg]
  have hs : Function.support g ⊆ Ioc (-1) 1 := by
    intro y hy
    have h : |y| < 1 := by
      by_contra! hn
      apply hy
      unfold g
      rw [hf.auto_support y hn,zero_mul]
    exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hneg : (∫ y in (0:ℝ)..1, g y) = ∫ y in (-1:ℝ)..0, g y := by
    simpa only [neg_zero,he] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1) g)
  change 2 * (∫ y in (0:ℝ)..1, g y) = _
  rw [two_mul]
  calc
    _ = (∫ y in (-1:ℝ)..0, g y) + (∫ y in (0:ℝ)..1, g y) := congrArg (· + _) hneg
    _ = ∫ y in (-1:ℝ)..1, g y :=
      intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ _) (hg.intervalIntegrable _ _)
    _ = ∫ y, g y := intervalIntegral.integral_eq_integral_of_support_subset hs
    _ = _ := taper_auto_cos hf u

theorem taper_inverse {f : ℝ → ℝ} (hf : IsTaper f) {a : ℝ} (ha : 0 < a) (L z : ℝ) :
    evenInverse (taperSpectrum f a L) a z = 2*L * (taperCos f (z*a))^2 := by
  let g (y : ℝ) := taperAuto f y * cos ((z*a)*y)
  have h (w : ℝ) : taperSpectrum f a L w * cos (z*w) = 2*L/a * g (w/a) := by
    rw [taperSpectrum,mul_assoc]
    unfold g
    rw [show z*a*(w/a) = z*w by field_simp]
  unfold evenInverse
  simp_rw [h]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div g ha.ne',
    zero_div,div_self ha.ne',smul_eq_mul,← taper_half hf]
  change 2 * (2*L/a * (a * ∫ y in (0:ℝ)..1, g y)) = 2*L * (2 * ∫ y in (0:ℝ)..1, g y)
  rw [← mul_assoc (2*L/a),div_mul_cancel₀ _ ha.ne',mul_left_comm]

end ShellAnalysis.V08
