import ShellAnalysis.Bounds08
import ShellAnalysis.Gamma08
import ShellAnalysis.Shell07

/-! The numerical coefficient and Appendix B are separate from the order
theorem. In particular, the sharp Mertens estimate is an input below. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

/-- Formula in Theorem 1 with the limiting value of the dispersion parameter. -/
def cStar := √(8 * gammaVariance * exp (gammaCost - 1) / (66/107))

theorem cStar_bounds : 3.72945314 < cStar ∧ cStar < 3.72945315 := by
  rw [cStar,paper08_coefficient]
  exact main_constant_bounds

/-- The leading coefficient in the dyadic bound, before the o(1). -/
theorem dyadic_constant_bounds : 7.45890628 < 2*cStar ∧ 2*cStar < 7.45890630 := by
  constructor <;> linarith [cStar_bounds.1,cStar_bounds.2]

/-- The optimization in §8.2, evaluated at the limiting scalar rate.
No claim of endpoint admissibility for the dispersion estimate is needed. -/
theorem coefficient_optimal :
    let ω := 2 * gammaVariance * exp (gammaCost - 1) / (66/107)
    (∀ b : ℝ, 0 < b → cStar ≤ 1/b + ω*b) ∧
      0 < 1/√ω ∧ 1/(1/√ω) + ω*(1/√ω) = cStar := by
  intro ω
  have hω : 0 < ω := by unfold ω; rw [gamma_variance]; positivity
  have hc : cStar = 2 * √ω := by
    rw [cStar]
    conv_rhs => lhs; rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2)]
    unfold ω
    congr 1
    ring
  rw [hc]
  exact V07.perron_optimum hω

/-- Literal transfer of the sharp v0.8 Mertens estimate to Corollary B.3. -/
theorem shell_corollary
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ)))) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) := by
  rw [show (3/2:ℝ) = 1+1/2 by norm_num] at h ⊢
  exact V07.shell_corollary (by linarith [cStar_bounds.1] : 0 ≤ cStar) h

end ShellAnalysis.V08
