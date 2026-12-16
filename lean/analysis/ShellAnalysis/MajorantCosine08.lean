import ShellAnalysis.MajorantKernel08
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # Paper 1, Appendix A.1. Cosine transform at a fixed Laplace parameter

The two exponentials have opposite slopes. At the upper endpoint their
sine terms cancel, leaving the squared modulus in the inverse transform.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real

private def cosinePrimitive (u a z w : ℝ) : ℝ :=
  (exp (-(u*w)) * (-u * cos (z*w) + z * sin (z*w)) -
    exp (-(u*(2*a-w))) * (u * cos (z*w) + z * sin (z*w))) / (u^2+z^2)

private theorem cosine_deriv {u : ℝ} (hu : 0 < u) (a z w : ℝ) :
    HasDerivAt (cosinePrimitive u a z)
      ((exp (-(u*w)) - exp (-(u*(2*a-w)))) * cos (z*w)) w := by
  have h₁ : HasDerivAt (fun x => -(u*x)) (-u) w :=
    ((hasDerivAt_id' w).const_mul u).neg.congr_deriv (by ring)
  have h₂ : HasDerivAt (fun x => -(u*(2*a-x))) u w :=
    (((hasDerivAt_id' w).const_sub (2*a)).const_mul u).neg.congr_deriv (by ring)
  have hz : HasDerivAt (fun x => z*x) z w :=
    ((hasDerivAt_id' w).const_mul z).congr_deriv (by ring)
  have hc (b : ℝ) : HasDerivAt (fun x => b * cos (z*x) + z * sin (z*x))
      (b * (-sin (z*w) * z) + z * (cos (z*w) * z)) w :=
    (hz.cos.const_mul b).add (hz.sin.const_mul z)
  refine (((h₁.exp.mul (hc (-u))).sub (h₂.exp.mul (hc u))).div_const (u^2+z^2)).congr_deriv ?_
  apply (div_eq_iff (by positivity : u^2+z^2 ≠ 0)).mpr
  ring

theorem cosine_slice {u : ℝ} (hu : 0 < u) (a z : ℝ) :
    2 * (∫ w in (0:ℝ)..a, (exp (-(u*w)) - exp (-(u*(2*a-w)))) * cos (z*w)) =
      2*u/(u^2+z^2)*(1-2*exp (-(u*a))*cos (z*a)+exp (-(u*a))^2) := by
  have hc : Continuous (fun w : ℝ =>
      (exp (-(u*w)) - exp (-(u*(2*a-w)))) * cos (z*w)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun w _ => cosine_deriv hu a z w) (hc.intervalIntegrable _ _)]
  unfold cosinePrimitive
  simp only [mul_zero, neg_zero, exp_zero, sin_zero, cos_zero, sub_zero]
  rw [show 2*a-a = a by ring, show -(u*(2*a)) = -(u*a) + -(u*a) by ring, exp_add]
  ring

end ShellAnalysis.V08
