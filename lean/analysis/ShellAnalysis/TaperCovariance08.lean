import ShellAnalysis.TaperFlat08

/-! # Appendix A.2. The low-frequency comparison by covariance -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

theorem taper_interval {f : ℝ → ℝ} (hf : IsTaper f) (u : ℝ) :
    (∫ x in (-(1/2):ℝ)..(1/2), f x) = 1 ∧
    (∫ x in (-(1/2):ℝ)..(1/2), f x * cos (u*x)) = taperCos f u := by
  have hs (x : ℝ) (hx : f x ≠ 0) : x ∈ Ioc (-(1/2):ℝ) (1/2) := by
    have h := abs_lt.mp (lt_of_not_ge (fun h => hx (hf.support x h)))
    exact ⟨h.1,h.2.le⟩
  constructor
  · rw [intervalIntegral.integral_eq_integral_of_support_subset
      (fun x hx => hs x hx),hf.mass]
  · apply intervalIntegral.integral_eq_integral_of_support_subset
    intro x hx
    exact hs x (fun h => hx (by simp [h]))

private theorem unit_covariance {f g : ℝ → ℝ} {a b : ℝ} (hab : b-a = 1)
    (hf : Continuous f) (hg : Continuous g) (hm : (∫ x in a..b, f x) = 1)
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, (f x-f y)*(g x-g y) ≥ 0) :
    (∫ x in a..b, g x) ≤ ∫ x in a..b, f x * g x := by
  have hab' : a ≤ b := by linarith
  have hc : Continuous (fun x => f x * g x) := hf.mul hg
  have hi := hg.intervalIntegrable a b (μ := volume)
  have hj := hf.intervalIntegrable a b (μ := volume)
  have hk := hc.intervalIntegrable a b (μ := volume)
  have h₁ (x : ℝ) (hx : x ∈ Icc a b) :
      f x * (∫ y in a..b, g y) + g x ≤ f x * g x + (∫ y in a..b, f y * g y) := by
    have h₂ := intervalIntegral.integral_mono_on hab'
      ((hi.const_mul (f x)).add (hj.mul_const (g x)))
      ((intervalIntegrable_const (c := f x*g x)).add hk)
      (fun y hy => by linarith only [h x hx y hy])
    rw [intervalIntegral.integral_add (hi.const_mul _) (hj.mul_const _),
      intervalIntegral.integral_const_mul,intervalIntegral.integral_mul_const,
      intervalIntegral.integral_add intervalIntegrable_const hk,
      intervalIntegral.integral_const,hm,hab,smul_eq_mul,one_mul,one_mul] at h₂
    exact h₂
  have h₃ := intervalIntegral.integral_mono_on hab'
    ((hj.mul_const (∫ y in a..b, g y)).add hi)
    (hk.add (intervalIntegrable_const (c := ∫ y in a..b, f y*g y))) h₁
  rw [intervalIntegral.integral_add (hj.mul_const _) hi,intervalIntegral.integral_mul_const,
    intervalIntegral.integral_add hk intervalIntegrable_const,
    intervalIntegral.integral_const,hm,hab,smul_eq_mul,one_mul,one_mul] at h₃
  linarith only [h₃]

theorem IsTaper.cos_near {f : ℝ → ℝ} (hf : IsTaper f) {u : ℝ} (hu : |u| ≤ 1) :
    0 ≤ flatCos u ∧ flatCos u ≤ taperCos f u := by
  have hb (x : ℝ) (h : x ∈ Icc (-(1/2):ℝ) (1/2)) : |u*x| ≤ π/2 := by
    rw [abs_mul]
    exact (mul_le_mul hu (abs_le.mpr h) (abs_nonneg _) zero_le_one).trans
      (by linarith only [two_le_pi])
  have hm (x : ℝ) (y : ℝ) (hy : y ∈ Icc (-(1/2):ℝ) (1/2)) (hxy : |x| ≤ |y|) :
      cos (u*y) ≤ cos (u*x) := by
    rw [← cos_abs (u*y),← cos_abs (u*x)]
    refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hb y hy,two_le_pi]) ?_
    rw [abs_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg _)
  obtain ⟨h₁,h₂⟩ := taper_interval hf u
  rw [← h₂,flatCos]
  constructor
  · apply intervalIntegral.integral_nonneg (by norm_num)
    intro x hx
    exact cos_nonneg_of_neg_pi_div_two_le_of_le (abs_le.mp (hb x hx)).1 (abs_le.mp (hb x hx)).2
  · refine unit_covariance (by norm_num) hf.cont (by fun_prop) h₁ ?_
    intro x hx y hy
    rcases le_total |x| |y| with h|h
    · exact mul_nonneg (sub_nonneg.mpr (hf.radial x y h)) (sub_nonneg.mpr (hm x y hy h))
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf.radial y x h))
        (sub_nonpos.mpr (hm y x hx h))

end ShellAnalysis.V08
