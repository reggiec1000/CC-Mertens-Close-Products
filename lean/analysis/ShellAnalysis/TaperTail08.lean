import ShellAnalysis.TaperShape08
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Paper 1, Appendix A.2. Uniform Fourier tail by translation

The symmetric difference at ±h has one sign on each half-line. Its
integral in absolute value is twice the mass in [-h,h]. Translating
through a quarter period then bounds the cosine transform. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

private theorem taper_translate (f : ℝ → ℝ) (c : ℝ) :
    (∫ x in Ioi (0:ℝ), f (x+c)) = ∫ x in Ioi c, f x := by
  rw [← integral_indicator measurableSet_Ioi,← integral_indicator measurableSet_Ioi,
    ← integral_add_right_eq_self (Ioi c |>.indicator f) c]
  apply integral_congr_ae
  filter_upwards with x
  simp only [indicator,mem_Ioi,lt_add_iff_pos_left]

theorem IsTaper.translate_bound (hf : IsTaper f) {h : ℝ} (hh : 0 ≤ h) :
    (∫ x : ℝ, |f (x + -h) - f (x+h)|) ≤ 8*h := by
  let d (x : ℝ) := f (x + -h) - f (x+h)
  have hd₁ := hf.integrable.comp_add_right (-h)
  have hd₂ := hf.integrable.comp_add_right h
  have hd : Integrable d := hd₁.sub hd₂
  have hz : (∫ x, d x) = 0 := by
    unfold d
    rw [integral_sub hd₁ hd₂,integral_add_right_eq_self f,integral_add_right_eq_self f,
      sub_self]
  have hident (x : ℝ) : |d x| = 2 * (Ioi 0).indicator d x - d x := by
    by_cases hx : 0 < x
    · have ha : 0 ≤ d x := sub_nonneg.mpr (hf.radial _ _
        (sq_le_sq.mp (by linarith only [mul_nonneg hx.le hh])))
      rw [abs_of_nonneg ha,indicator_of_mem (mem_Ioi.mpr hx)]
      ring
    · have ha : d x ≤ 0 := sub_nonpos.mpr (hf.radial _ _
        (sq_le_sq.mp (by linarith only [mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hh])))
      rw [abs_of_nonpos ha,indicator_of_notMem (show x ∉ Ioi 0 from hx),mul_zero,zero_sub]
  have hle : -h ≤ h := by linarith
  have hm : (∫ x in Ioi (0:ℝ), d x) ≤ 4*h := by
    unfold d
    rw [integral_sub hd₁.integrableOn hd₂.integrableOn,taper_translate,taper_translate,
      intervalIntegral.integral_Ioi_sub_Ioi hf.integrable.integrableOn hle]
    refine (intervalIntegral.integral_mono hle (hf.cont.intervalIntegrable _ _)
      intervalIntegrable_const (show f ≤ (fun _ => (2:ℝ)) from hf.bound)).trans_eq ?_
    rw [intervalIntegral.integral_const,smul_eq_mul]
    ring
  change (∫ x, |d x|) ≤ _
  simp_rw [hident]
  rw [integral_sub ((hd.indicator measurableSet_Ioi).const_mul 2) hd,integral_const_mul,
    integral_indicator measurableSet_Ioi,hz]
  linarith only [hm]

private theorem taper_positive_tail (hf : IsTaper f) {u : ℝ} (hu : 0 < u) :
    |u * taperCos f u| ≤ 10 := by
  let h := π/(2*u)
  have hh : 0 ≤ h := by unfold h; positivity
  have he : u*h = π/2 := by unfold h; field_simp
  let g (x : ℝ) := f x * cos (u*x)
  have hg : Integrable g := by
    have hc : Continuous (fun x : ℝ => cos (u*x)) := by fun_prop
    exact (hf.cont.mul hc).integrable_of_hasCompactSupport hf.compact.mul_right
  have hsin (x : ℝ) : (f (x + -h) - f (x+h))*sin (u*x) = g (x + -h) + g (x+h) := by
    unfold g
    rw [show u*(x + -h) = u*x-π/2 by linarith only [he],
      show u*(x+h) = u*x+π/2 by linarith only [he],cos_sub_pi_div_two,cos_add_pi_div_two]
    ring
  have habs : |∫ x : ℝ, (f (x + -h) - f (x+h))*sin (u*x)| ≤ 8*h := by
    rw [← Real.norm_eq_abs]
    refine le_trans (norm_integral_le_of_norm_le
      (show Integrable (fun x => |f (x + -h) - f (x+h)|) from
        ((hf.integrable.comp_add_right (-h)).sub (hf.integrable.comp_add_right h)).abs) ?_)
      (hf.translate_bound hh)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)
  simp_rw [hsin] at habs
  rw [integral_add (hg.comp_add_right _) (hg.comp_add_right _),
    integral_add_right_eq_self g,integral_add_right_eq_self g,← two_mul,abs_mul,
    abs_of_pos (show (0:ℝ) < 2 by norm_num)] at habs
  change |u * (∫ x : ℝ, g x)| ≤ _
  rw [abs_mul,abs_of_pos hu]
  linarith only [mul_le_mul_of_nonneg_left habs hu.le,he,Real.pi_le_four]

theorem IsTaper.cos_tail (hf : IsTaper f) {u : ℝ} (hu : u ≠ 0) : |u * taperCos f u| ≤ 10 := by
  rcases hu.lt_or_gt with h|h
  · have he : taperCos f (-u) = taperCos f u := by
      simp only [taperCos,neg_mul,cos_neg]
    simpa only [he,neg_mul,abs_neg] using taper_positive_tail hf (neg_pos.mpr h)
  · exact taper_positive_tail hf h

end ShellAnalysis.V08
