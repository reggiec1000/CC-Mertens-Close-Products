import Mathlib.Analysis.Complex.JensenFormula

/-! Lower bound for the boundary term in the Poisson–Jensen formula.
We only need that the kernel is nonnegative and at most 25. -/
noncomputable section
namespace ShellAnalysis
open Real Metric MeasureTheory MeromorphicOn

private theorem jensen_mean {c : ℂ} {f : ℂ → ℂ}
    (ha : AnalyticOnNhd ℂ f (closedBall c |(13/8:ℝ)|)) (hc : f c ≠ 0) :
    log ‖f c‖ ≤ circleAverage (fun z => log ‖f z‖) c (13/8) := by
  rw [ha.circleAverage_log_norm hc]
  apply le_add_of_nonneg_left
  apply finsum_nonneg
  intro z
  by_cases hz : z ∈ closedBall c |(13/8:ℝ)|
  · by_cases he : z = c
    · subst z
      rw [ha.divisor_apply hz, (ha c hz).analyticOrderAt_eq_zero.mpr hc]
      simp
    apply mul_nonneg (mod_cast ha.divisor_nonneg ..)
    have hn : 0 < ‖c-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm he))
    apply log_nonneg
    rw [← div_eq_mul_inv, le_div_iff₀ hn, one_mul]
    simpa only [mem_closedBall, dist_eq_norm', abs_of_pos (by norm_num : (0:ℝ)<13/8)] using hz
  · simp [hz]

private theorem poisson_bounds {c w z : ℂ} (hw : ‖w-c‖ ≤ 3/2)
    (hz : z ∈ sphere c |(13/8:ℝ)|) : 0 ≤ poissonKernel c w z ∧ poissonKernel c w z ≤ 25 := by
  rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ)<13/8)] at hz
  have h := norm_sub_norm_le (z-c) (w-c)
  rw [hz] at h
  have hp : 0 < ‖z-c-(w-c)‖ := by linarith
  rw [poissonKernel_def, hz]
  constructor
  · exact div_nonneg (by nlinarith [norm_nonneg (w-c)]) (sq_nonneg _)
  rw [div_le_iff₀ (by positivity)]
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ 13/8 - ‖w-c‖) h 2
  nlinarith [mul_nonneg (show 0 ≤ 3/2 - ‖w-c‖ by linarith)
    (show 0 ≤ 13/8 - ‖w-c‖ by linarith)]

theorem jensen_circle {M : ℝ} {c w : ℂ} {f : ℂ → ℂ} (hM : 1 ≤ M)
    (ha : AnalyticOnNhd ℂ f (closedBall c (7/4))) (hc : f c ≠ 0)
    (hub : ∀ z ∈ closedBall c (7/4), ‖f z‖ ≤ M) (hw : ‖w-c‖ ≤ 3/2) :
    (-25) * Real.log (M / ‖f c‖) ≤
      circleAverage (poissonKernel c w • (Real.log ‖f ·‖)) c (13/8) := by
  have hsub : closedBall c |(13/8:ℝ)| ⊆ closedBall c (7/4) :=
    closedBall_subset_closedBall (by norm_num)
  let g := fun z => log ‖f z‖
  have hg : CircleIntegrable g c (13/8) :=
    ((ha.mono hsub).mono sphere_subset_closedBall).meromorphicOn.circleIntegrable_log_norm
  have hw' : w ∉ sphere c |(13/8:ℝ)| := by
    rw [mem_sphere, dist_eq_norm, abs_of_pos (by norm_num : (0:ℝ)<13/8)]
    linarith
  have hm := circleIntegrable_const (log M) c (13/8)
  have hb : CircleIntegrable (poissonKernel c w • g) c (13/8) := by fun_prop
  have h₁ : CircleIntegrable ((25:ℝ) • (g - fun _ => log M)) c (13/8) := by fun_prop
  apply le_trans _ (circleAverage_mono h₁ hb ?_)
  · rw [circleAverage_smul, circleAverage_sub hg hm, circleAverage_const,
      smul_eq_mul, log_div (by linarith) (norm_ne_zero_iff.mpr hc)]
    have hav : log ‖f c‖ ≤ circleAverage g c (13/8) := jensen_mean (ha.mono hsub) hc
    linarith
  intro z hz
  obtain ⟨hn, hu⟩ := poisson_bounds hw hz
  have hgz : g z ≤ log M := by
    rcases eq_zero_or_norm_pos (f z) with h|h
    · simpa [g, h] using log_nonneg hM
    exact log_le_log h (hub z (hsub (sphere_subset_closedBall hz)))
  change 25 * (g z - log M) ≤ poissonKernel c w z * g z
  nlinarith [mul_nonneg hn (log_nonneg hM)]

end ShellAnalysis
