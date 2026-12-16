import ShellAnalysis.TaperData08
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod

/-! # Appendix A.2. Cosine transform of the autocorrelation

The double integral has compact support. Translation by x then
separates the two variables, and evenness eliminates the sine term.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

private theorem taper_sine (hf : IsTaper f) (u : ℝ) :
    (∫ x : ℝ, f x * sin (u*x)) = 0 := by
  have h := integral_neg_eq_self (fun x => f x * sin (u*x)) volume
  simp only [hf.even,mul_neg,sin_neg,integral_neg] at h
  linarith only [h]

private theorem taper_row (hf : IsTaper f) (u x : ℝ) :
    (∫ y : ℝ, f x * f (y-x) * cos (u*y)) = f x * cos (u*x) * taperCos f u := by
  have hc : Integrable (fun y : ℝ => f y * cos (u*y)) :=
    (hf.cont.mul (by fun_prop : Continuous (fun y : ℝ => cos (u*y)))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hf.compact)
  have hs : Integrable (fun y : ℝ => f y * sin (u*y)) :=
    (hf.cont.mul (by fun_prop : Continuous (fun y : ℝ => sin (u*y)))).integrable_of_hasCompactSupport
      (HasCompactSupport.mul_right hf.compact)
  have he (y : ℝ) :
      f x * f (x+y-x) * cos (u*(x+y)) =
      f x * cos (u*x) * (f y * cos (u*y)) - f x * sin (u*x) * (f y * sin (u*y)) := by
    rw [add_sub_cancel_left,mul_add,cos_add]
    ring
  rw [← integral_add_left_eq_self (fun y => f x * f (y-x) * cos (u*y)) x]
  simp_rw [he]
  rw [integral_sub (hc.const_mul _) (hs.const_mul _),
    integral_const_mul,integral_const_mul,taper_sine hf,mul_zero,sub_zero]
  rfl

private theorem taper_integrable_pair (hf : IsTaper f) (u : ℝ) :
    Integrable (Function.uncurry (fun y x : ℝ => f x * f (y-x) * cos (u*y)))
      (volume.prod volume) := by
  change Integrable (fun p : ℝ × ℝ => f p.2 * f (p.1-p.2) * cos (u*p.1)) _
  have h := hf.cont
  apply Continuous.integrable_of_hasCompactSupport (by fun_prop)
  apply HasCompactSupport.intro'
    ((isCompact_Icc (a := (-1:ℝ)) (b := 1)).prod (isCompact_Icc (a := (-1:ℝ)) (b := 1)))
    (isClosed_Icc.prod isClosed_Icc)
  rintro ⟨y,x⟩ hout
  change f x * f (y-x) * cos (u*y) = 0
  by_cases hx : 1/2 ≤ |x|
  · rw [hf.support x hx,zero_mul,zero_mul]
  by_cases hy : 1/2 ≤ |y-x|
  · rw [hf.support (y-x) hy,mul_zero,zero_mul]
  obtain ⟨hx₁,hx₂⟩ := abs_lt.mp (not_le.mp hx)
  obtain ⟨hy₁,hy₂⟩ := abs_lt.mp (not_le.mp hy)
  exact (hout (show y ∈ Icc (-1:ℝ) 1 ∧ x ∈ Icc (-1:ℝ) 1 from
    ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩)).elim

theorem taper_auto_cos (hf : IsTaper f) (u : ℝ) :
    (∫ y : ℝ, taperAuto f y * cos (u*y)) = (taperCos f u)^2 := by
  simp_rw [taperAuto, ← integral_mul_const]
  rw [integral_integral_swap (taper_integrable_pair hf u)]
  simp_rw [taper_row hf]
  rw [integral_mul_const,sq]
  rfl

end ShellAnalysis.V08
