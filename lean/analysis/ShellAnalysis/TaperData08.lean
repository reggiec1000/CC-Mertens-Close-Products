import ShellAnalysis.MajorantZeros08

/-! # Paper 1, Appendix A.2. Real autocorrelations

The taper has mass one and height at most two on the interval
[-1/2,1/2]. The untapered rectangle is handled separately. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

structure IsTaper (f : ℝ → ℝ) : Prop where
  cont : Continuous f
  nonneg : ∀ x, 0 ≤ f x
  bound : ∀ x, f x ≤ 2
  support : ∀ x, 1/2 ≤ |x| → f x = 0
  radial : ∀ x y, |x| ≤ |y| → f y ≤ f x
  mass : (∫ x : ℝ, f x) = 1

def taperAuto (f : ℝ → ℝ) (y : ℝ) : ℝ :=
  ∫ x : ℝ, f x * f (y-x)

def taperCos (f : ℝ → ℝ) (u : ℝ) : ℝ :=
  ∫ x : ℝ, f x * cos (u*x)

def taperSpectrum (f : ℝ → ℝ) (a L w : ℝ) : ℝ :=
  2*L/a * taperAuto f (w/a)

def flatSpectrum (a L w : ℝ) : ℝ :=
  2*L/a * (1-w/a)

theorem IsTaper.even {f : ℝ → ℝ} (hf : IsTaper f) (x : ℝ) : f (-x) = f x :=
  le_antisymm (hf.radial x _ (abs_neg x).ge) (hf.radial _ x (abs_neg x).le)

theorem IsTaper.compact {f : ℝ → ℝ} (hf : IsTaper f) : HasCompactSupport f := by
  apply HasCompactSupport.intro' (isCompact_Icc (a := -(1/2:ℝ)) (b := 1/2))
  · exact isClosed_Icc
  intro x hx
  apply hf.support
  by_contra! h
  exact hx ⟨(abs_lt.mp h).1.le,(abs_lt.mp h).2.le⟩

theorem IsTaper.integrable {f : ℝ → ℝ} (hf : IsTaper f) : Integrable f :=
  hf.cont.integrable_of_hasCompactSupport hf.compact

end ShellAnalysis.V08
