import ShellAnalysis.TaperData08

/-! # Paper 1, Appendix A.2. Continuity, support and mass of the taper spectrum -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

theorem IsTaper.auto_cont (hf : IsTaper f) : Continuous (taperAuto f) := by
  apply continuous_of_dominated (F := fun y x : ℝ => f x * f (y-x))
    (bound := fun x => f x * 2)
  · intro y
    exact (hf.cont.mul (hf.cont.comp (continuous_const.sub continuous_id))).aestronglyMeasurable
  · intro y
    filter_upwards with x
    rw [Real.norm_of_nonneg (mul_nonneg (hf.nonneg x) (hf.nonneg (y-x)))]
    exact mul_le_mul_of_nonneg_left (hf.bound _) (hf.nonneg _)
  · exact hf.integrable.mul_const _
  · filter_upwards with x
    exact continuous_const.mul (hf.cont.comp (continuous_id.sub continuous_const))

theorem IsTaper.auto_support (hf : IsTaper f) (y : ℝ) (hy : 1 ≤ |y|) :
    taperAuto f y = 0 := by
  have hz (x : ℝ) : f x * f (y-x) = 0 := by
    by_cases hx : 1/2 ≤ |x|
    · rw [hf.support x hx,zero_mul]
    · have ht : |y| ≤ |x| + |y-x| := by
        simpa only [show x+(y-x) = y by ring] using abs_add_le x (y-x)
      rw [hf.support (y-x) (by linarith only [hx,ht,hy]),mul_zero]
  simp only [taperAuto,hz,integral_zero]

theorem IsTaper.auto_integrable (hf : IsTaper f) (y : ℝ) :
    Integrable (fun x => f x * f (y-x)) :=
  (hf.cont.mul (hf.cont.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
    hf.compact.mul_right

theorem IsTaper.auto_bound (hf : IsTaper f) : taperAuto f 0 ≤ 2 := by
  refine (integral_mono (hf.auto_integrable 0) (hf.integrable.mul_const 2)
    (fun x => mul_le_mul_of_nonneg_left (hf.bound _) (hf.nonneg _))).trans_eq ?_
  rw [integral_mul_const,hf.mass,one_mul]

theorem IsTaper.auto_even (hf : IsTaper f) (x : ℝ) : taperAuto f (-x) = taperAuto f x := by
  unfold taperAuto
  rw [← integral_neg_eq_self (fun y => f y * f (-x-y))]
  simp only [hf.even,show ∀ y : ℝ, -x- -y = -(x-y) from fun y => by ring]

end ShellAnalysis.V08
