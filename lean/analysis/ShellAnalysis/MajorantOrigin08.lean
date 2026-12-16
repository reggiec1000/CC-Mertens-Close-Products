import ShellAnalysis.MajorantKernel08
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! # Paper 1, Appendix A.1. Fourier mass at the origin

The coordinate convention of MajorantKernel08 divides K(0) by 2π.
The fundamental theorem of calculus gives both endpoint contributions
before any estimate on the shift or the cutoff.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real

private theorem origin_fraction {a x : ℝ} (ha : 0 < a) (hx : 0 < 1-x) :
    1 + 2/a * (x*a/(1-x)) = (1-x*x)/(1-x)^2 := by
  rw [← mul_div_assoc, mul_comm x a, ← mul_assoc, div_mul_cancel₀ _ ha.ne',
    eq_div_iff (pow_ne_zero 2 hx.ne'), add_mul, one_mul, sq, ← mul_assoc,
    div_mul_cancel₀ _ hx.ne']
  ring

private theorem origin_deriv {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (fun x : ℝ => x + 2/a * log (1-exp (-(x*a))))
      ((exp (-(u*0)) - exp (-(u*(2*a-0)))) / (1-exp (-(u*a)))^2) u := by
  have hd : 0 < 1 - exp (-(u*a)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hu ha)))
  have hi : HasDerivAt (fun x : ℝ => 1-exp (-(x*a))) (exp (-(u*a))*a) u := by
    refine ((((hasDerivAt_id' u).mul_const a).neg.exp).const_sub 1).congr_deriv ?_
    simp only [Pi.neg_apply]
    ring
  refine ((hasDerivAt_id' u).add ((hi.log hd.ne').const_mul (2/a))).congr_deriv ?_
  rw [mul_zero, neg_zero, exp_zero, show -(u*(2*a-0)) = -(u*a) + -(u*a) by ring, exp_add]
  exact origin_fraction ha hd

theorem majorantKernel_zero {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a) :
    majorantKernel α a 0 =
      2 - α + 2/a * (log (1-exp (-(2*a))) + log (1/(1-exp (-(α*a))))) := by
  have hpos (u : ℝ) (hu : u ∈ Set.uIcc α 2) : 0 < u := by
    rw [Set.uIcc_of_le (by linarith only [hα'] : α ≤ 2)] at hu
    exact hα.trans_le hu.1
  have hc : ContinuousOn (fun u : ℝ =>
      (exp (-(u*0)) - exp (-(u*(2*a-0)))) / (1-exp (-(u*a)))^2) (Set.uIcc α 2) := by
    have hnum : Continuous (fun u : ℝ => exp (-(u*0)) - exp (-(u*(2*a-0)))) := by fun_prop
    have hden : Continuous (fun u : ℝ => (1-exp (-(u*a)))^2) := by fun_prop
    refine hnum.continuousOn.div hden.continuousOn fun u hu => ?_
    exact pow_ne_zero 2 (sub_pos.mpr (exp_lt_one_iff.mpr
      (neg_neg_of_pos (mul_pos (hpos u hu) ha)))).ne'
  rw [majorantKernel, intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun u hu => origin_deriv ha (hpos u hu)) hc.intervalIntegrable, one_div, log_inv]
  ring

/-- Uniform in the shift, including αa ≥ 1. -/
theorem majorantKernel_zero_le {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 1 ≤ a) (hl : log (1/α) ≤ 10*a) :
    majorantKernel α a 0 ≤ 24 := by
  have ha₀ := zero_lt_one.trans_le ha
  have hu : log (1-exp (-(2*a))) ≤ 0 :=
    log_nonpos (sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith only [ha])))
      (sub_le_self _ (exp_pos _).le)
  have hm : max (log (1/(α*a))) 0 ≤ 10*a := by
    refine max_le ((log_le_log (by positivity) ?_).trans hl) (by positivity)
    exact one_div_le_one_div_of_le hα (le_mul_of_one_le_right hα.le ha)
  have he : 2/a * (log (1-exp (-(2*a))) + log (1/(1-exp (-(α*a))))) ≤ 22 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ ha₀]
    linarith only [hu, (log_exp_loss (mul_pos hα ha₀)).2, hm, ha]
  rw [majorantKernel_zero hα hα' ha₀]
  linarith only [he,hα]

end ShellAnalysis.V08
