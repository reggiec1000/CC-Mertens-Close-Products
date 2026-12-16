import ShellAnalysis.MajorantReal08
import ShellAnalysis.MajorantCosine08
import Mathlib.MeasureTheory.Integral.Prod

/-! # Appendix A.1. Inverting the even Fourier kernel

The change of variables w = 2πν cancels the factor 2π in K.
The positive and negative frequencies give the factor two below.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Set MeasureTheory

def evenInverse (K : ℝ → ℝ) (a z : ℝ) : ℝ :=
  2 * ∫ w in (0:ℝ)..a, K w * cos (z*w)

theorem majorant_inverse {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a)
    (z : ℝ) :
    evenInverse (majorantKernel α a) a z = majorantReal α a z := by
  let F (w u : ℝ) := (exp (-(u*w)) - exp (-(u*(2*a-w)))) / (1-exp (-(u*a)))^2 *
    cos (z*w)
  have hle : α ≤ 2 := by linarith only [hα']
  have hc : ContinuousOn (Function.uncurry F) (uIcc 0 a ×ˢ uIcc α 2) := by
    change ContinuousOn (fun x : ℝ × ℝ => (exp (-(x.2*x.1)) -
      exp (-(x.2*(2*a-x.1)))) / (1-exp (-(x.2*a)))^2 * cos (z*x.1)) _
    have hnum : Continuous (fun x : ℝ × ℝ => exp (-(x.2*x.1)) -
        exp (-(x.2*(2*a-x.1)))) := by fun_prop
    have hden : Continuous (fun x : ℝ × ℝ => (1-exp (-(x.2*a)))^2) := by fun_prop
    have hcos : Continuous (fun x : ℝ × ℝ => cos (z*x.1)) := by fun_prop
    refine (hnum.continuousOn.div hden.continuousOn ?_).mul hcos.continuousOn
    intro x hx
    have hu : x.2 ∈ uIcc α 2 := hx.2
    rw [uIcc_of_le hle] at hu
    exact pow_ne_zero 2 (sub_pos.mpr (exp_lt_one_iff.mpr
      (neg_neg_of_pos (mul_pos (hα.trans_le hu.1) ha)))).ne'
  have hi : IntegrableOn (Function.uncurry F) (uIoc 0 a ×ˢ uIoc α 2) :=
    (hc.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  unfold evenInverse majorantKernel
  simp_rw [← intervalIntegral.integral_mul_const]
  rw [intervalIntegral_intervalIntegral_swap hi, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro u hu
  rw [uIcc_of_le hle] at hu
  have h := cosine_slice (hα.trans_le hu.1) a z
  unfold F
  have he (w : ℝ) : (exp (-(u*w)) - exp (-(u*(2*a-w)))) / (1-exp (-(u*a)))^2 *
      cos (z*w) = (exp (-(u*w)) - exp (-(u*(2*a-w)))) * cos (z*w) /
        (1-exp (-(u*a)))^2 := by ring
  simp_rw [he]
  rw [intervalIntegral.integral_div, ← mul_div_assoc, h]
  ring

end ShellAnalysis.V08
