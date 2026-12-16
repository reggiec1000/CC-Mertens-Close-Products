import ShellAnalysis.Coefficient
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! # Paper 1, Appendix A.1. The Fourier kernel in logarithmic units

At 0 ≤ z ≤ a this is K(z/(2π))/(2π), using v = 2πu and a = 2πΔ.
Only these frequencies occur in the explicit formula. -/
noncomputable section
namespace ShellAnalysis.V08
open Real

def majorantKernel (α a z : ℝ) : ℝ :=
  ∫ u in α..(2:ℝ), (exp (-(u*z)) - exp (-(u*(2*a-z)))) / (1-exp (-(u*a)))^2

/-- The positive-frequency Laplace series, including the shift. -/
def kernelSeries (β a z : ℝ) : ℝ := ∑' j : ℕ, ((j:ℝ)+1) *
  (exp (-(β*(z+j*a))) / (z+j*a) -
    exp (-(β*(((j:ℝ)+2)*a-z))) / (((j:ℝ)+2)*a-z))

end ShellAnalysis.V08
