import ShellAnalysis.MajorantKernel08

/-! # Paper 1, Appendix A.1. Shape of the Fourier kernel

Clamp the integration variable below at α to get a jointly continuous
integrand on the full plane without changing the integral. As the frequency
increases, the first exponential decreases and the subtracted one increases.
-/
namespace ShellAnalysis.V08
open Real

theorem majorantKernel_shape {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a) :
    ContinuousOn (majorantKernel α a) (Set.Icc 0 a) ∧
      AntitoneOn (majorantKernel α a) (Set.Icc 0 a) ∧ majorantKernel α a a = 0 := by
  let f (z u : ℝ) := (exp (-(max α u*z)) - exp (-(max α u*(2*a-z)))) /
    (1-exp (-(max α u*a)))^2
  have hα₂ : α ≤ 2 := hα'.trans (by norm_num)
  have hu (u : ℝ) : 0 < max α u := hα.trans_le (le_max_left _ _)
  have hc : Continuous (Function.uncurry f) := by
    have hn : Continuous (fun p : ℝ × ℝ =>
        exp (-(max α p.2*p.1)) - exp (-(max α p.2*(2*a-p.1)))) := by fun_prop
    have hd : Continuous (fun p : ℝ × ℝ => (1-exp (-(max α p.2*a)))^2) := by fun_prop
    refine hn.div hd ?_
    intro p
    exact pow_ne_zero 2 (sub_pos.mpr
      (exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos (hu p.2) ha)))).ne'
  have he : majorantKernel α a = fun z => ∫ u in α..(2:ℝ), f z u := by
    funext z
    apply intervalIntegral.integral_congr
    intro u h
    rw [Set.uIcc_of_le hα₂] at h
    simp only [f, max_eq_right h.1]
  rw [he]
  refine ⟨(intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    hc α 2).continuousOn, ?_, ?_⟩
  · intro x _ y _ hxy
    apply intervalIntegral.integral_mono_on hα₂
      ((hc.uncurry_left y).intervalIntegrable _ _) ((hc.uncurry_left x).intervalIntegrable _ _)
    intro u _
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact sub_le_sub
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hxy (hu u).le)))
      (exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left
        (sub_le_sub_left hxy _) (hu u).le)))
  · simp [f, show 2*a-a = a by ring]

theorem majorantKernel_nonneg {α a z : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a)
    (hz : z ∈ Set.Icc 0 a) : 0 ≤ majorantKernel α a z := by
  obtain ⟨_,hm,he⟩ := majorantKernel_shape hα hα' ha
  exact he.symm.le.trans (hm hz ⟨ha.le,le_rfl⟩ hz.2)

end ShellAnalysis.V08
