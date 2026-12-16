import ShellAnalysis.TaperData08
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Appendix A.2. The untapered triangle and its exact inverse -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

def flatCos (u : ℝ) : ℝ := ∫ x in (-(1/2):ℝ)..(1/2), cos (u*x)

theorem flatCos_nonzero {u : ℝ} (hu : u ≠ 0) : flatCos u = 2*sin (u/2)/u := by
  rw [flatCos, intervalIntegral.integral_comp_mul_left cos hu, integral_cos,
    smul_eq_mul, mul_neg, mul_one_div, sin_neg]
  ring

theorem flatCos_zero : flatCos 0 = 1 := by
  norm_num [flatCos]

private theorem triangle_integral {a z : ℝ} (ha : 0 < a) (hz : z ≠ 0) :
    (∫ w in (0:ℝ)..a, (1-w/a)*cos (z*w)) = (1-cos (z*a))/(a*z^2) := by
  let F (w : ℝ) := (1-w/a)*sin (z*w)/z - cos (z*w)/(a*z^2)
  have hd (w : ℝ) : HasDerivAt F ((1-w/a)*cos (z*w)) w := by
    have hu : HasDerivAt (fun t => z*t) z w :=
      ((hasDerivAt_id' w).const_mul z).congr_deriv (by ring)
    refine ((((((hasDerivAt_id' w).div_const a).const_sub 1).mul hu.sin).div_const z).sub
      (hu.cos.div_const (a*z^2))).congr_deriv ?_
    field_simp
    ring
  have hc : Continuous (fun w : ℝ => (1-w/a)*cos (z*w)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun w _ => hd w) (hc.intervalIntegrable _ _)]
  simp only [F,mul_zero,cos_zero,sin_zero,div_self ha.ne']
  ring

theorem flat_inverse {a : ℝ} (ha : 0 < a) (L z : ℝ) :
    evenInverse (flatSpectrum a L) a z = 2*L * (flatCos (z*a))^2 := by
  unfold evenInverse flatSpectrum
  simp_rw [mul_assoc (2*L/a)]
  rw [intervalIntegral.integral_const_mul]
  by_cases hz : z = 0
  · simp only [hz,zero_mul,cos_zero,mul_one,flatCos_zero,one_pow]
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      ((by fun_prop : Continuous (fun w : ℝ => w/a)).intervalIntegrable _ _),
      intervalIntegral.integral_const,intervalIntegral.integral_div,integral_id,smul_eq_mul]
    field_simp
    ring
  rw [triangle_integral ha hz, flatCos_nonzero (mul_ne_zero hz ha.ne')]
  have hcos : cos (z*a) = 1 - 2*sin (z*a/2)^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul_eq_one_sub (z*a/2)
  rw [hcos]
  field_simp
  ring

end ShellAnalysis.V08
