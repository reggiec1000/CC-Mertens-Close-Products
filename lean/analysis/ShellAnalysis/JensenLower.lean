import ShellAnalysis.JensenCircle
import ShellAnalysis.JensenZeros

/-! Local lower bound for an analytic function from boundary size, a
nonvanishing central value and separation of the test point from zeros. -/

noncomputable section
namespace ShellAnalysis
open Real Metric

theorem jensen_lower {M Y : ℝ} {c w : ℂ} {f : ℂ → ℂ}
    (hM : 1 ≤ M) (hY : 1 ≤ Y) (ha : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : f c ≠ 0) (hub : ∀ z ∈ closedBall c (7/4), ‖f z‖ ≤ M)
    (hw : ‖w-c‖ ≤ 3/2) (hd : ∀ z : ℂ, f z = 0 → 1/Y ≤ ‖w-z‖) :
    -log ‖f w‖ ≤ (25 + log (4*Y) / log (14/13)) * log (M / ‖f c‖) := by
  have hA : AnalyticOnNhd ℂ f (closedBall c (13/8)) :=
    ha.mono (closedBall_subset_closedBall (by norm_num))
  have h₁ : w ∈ ball c (13/8) := by rw [mem_ball, dist_eq_norm]; linarith
  have h₂ : f w ≠ 0 := by
    intro he
    have hy₀ := zero_lt_one.trans_le hY
    have hh := (one_div_pos.mpr hy₀).trans_le (hd w he)
    simp at hh
  have hw' := hA w (ball_subset_closedBall h₁)
  have h₃ := hw'.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr h₂
  have hj := MeromorphicOn.log_norm_meromorphicTrailingCoeffAt h₁ h₃ hA.meromorphicOn
  rw [hw'.meromorphicTrailingCoeffAt_of_ne_zero h₂] at hj
  linarith only [hj, jensen_circle hM ha hc hub hw, jensen_zeros hM hY ha hc hub hw hd]

end ShellAnalysis
