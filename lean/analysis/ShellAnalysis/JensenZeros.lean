import Mathlib.Analysis.Complex.JensenFormula

/-!
# Controlling the zero terms in the local Poisson–Jensen formula

Count the zeros inside radius 13/8 by Jensen's inequality at radius 7/4.
Each zero is at least 1/Y from the evaluation point, so its canonical
factor costs at most log (4Y) per unit of multiplicity.
-/

noncomputable section
namespace ShellAnalysis
open Function MeromorphicOn Metric Real

private theorem jensen_factor {c z w : ℂ} {Y : ℝ}
    (hy : 1 ≤ Y) (hw : ‖w-c‖ ≤ 3/2) (hz : z ∈ ball c (13/8)) (hd : 1/Y ≤ ‖w-z‖) :
    log ‖Complex.canonicalFactor (13/8) (z-c) (w-c)‖ ≤ log (4*Y) := by
  have hy₀ := zero_lt_one.trans_le hy
  have hpos := (one_div_pos.mpr hy₀).trans_le hd
  have hdist : 1 ≤ Y * ‖w-z‖ := by linarith only [(div_le_iff₀ hy₀).mp hd]
  rw [mem_ball, dist_eq_norm] at hz
  rcases eq_zero_or_norm_pos (Complex.canonicalFactor (13/8) (z-c) (w-c)) with h | h
  · rw [h, norm_zero, log_zero]
    exact log_nonneg (by linarith)
  apply log_le_log h
  rw [Complex.canonicalFactor_apply, norm_div, norm_mul, sub_sub_sub_cancel_right,
    Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 13/8),
    div_le_iff₀ (by positivity)]
  apply (norm_sub_le ..).trans
  rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 13/8),
    norm_mul, Complex.norm_conj]
  linarith only [hdist, mul_le_mul hz.le hw (norm_nonneg _) (by norm_num)]

theorem jensen_zeros {M Y : ℝ} {c w : ℂ} {f : ℂ → ℂ}
    (hM : 1 ≤ M) (hY : 1 ≤ Y) (ha : AnalyticOnNhd ℂ f (closedBall c (7/4)))
    (hc : f c ≠ 0) (hub : ∀ z ∈ closedBall c (7/4), ‖f z‖ ≤ M)
    (hw : ‖w-c‖ ≤ 3/2) (hd : ∀ z : ℂ, f z = 0 → 1/Y ≤ ‖w-z‖) :
    (∑ᶠ z, (divisor f (ball c (13/8)) z : ℝ) *
      log ‖Complex.canonicalFactor (13/8) (z-c) (w-c)‖) ≤
      log (4*Y) / log (14/13) * log (M / ‖f c‖) := by
  have hA : AnalyticOnNhd ℂ f (closedBall c (13/8)) :=
    ha.mono (closedBall_subset_closedBall (by norm_num))
  have hB := hA.mono ball_subset_closedBall
  have hfin := (divisor f (closedBall c (13/8))).finiteSupport (isCompact_closedBall ..)
  have hcount : (∑ᶠ z, (divisor f (closedBall c (13/8)) z : ℝ)) ≤
      log (M / ‖f c‖) / log (14/13) := by
    have h := AnalyticOnNhd.sum_divisor_le (f := f) (c := c) (r := 13/8) (R := 7/4)
      (by norm_num) (by norm_num) hM (by rw [abs_of_pos (by norm_num : (0:ℝ) < 7/4)]; exact ha) hc
      (by rw [abs_of_pos (by norm_num : (0:ℝ) < 7/4)]
          exact fun z hz => hub z (sphere_subset_closedBall hz))
    rw [abs_of_pos (by norm_num : (0:ℝ) < 13/8),
      show (7/4:ℝ)/(13/8) = 14/13 by norm_num] at h
    exact (map_finsum (Int.castRingHom ℝ) hfin).symm.le.trans h
  have hy : 0 ≤ log (4*Y) := log_nonneg (by linarith)
  calc
    _ ≤ ∑ᶠ z, (divisor f (closedBall c (13/8)) z : ℝ) * log (4*Y) := by
      refine finsum_le_finsum ?_ ?_ fun z => ?_
      · exact hA.meromorphicOn.divisor_ball_support_finite.subset (by
          intro z hz; simp only [mem_support, ne_eq] at hz ⊢; intro he; simp [he] at hz)
      · exact hfin.subset (by
          intro z hz; simp only [mem_support, ne_eq] at hz ⊢; intro he; simp [he] at hz)
      · have hnn : 0 ≤ (divisor f (closedBall c (13/8)) z : ℝ) :=
          by exact_mod_cast hA.divisor_nonneg z
        by_cases hz : z ∈ ball c (13/8)
        · have hz' := ball_subset_closedBall hz
          have he : divisor f (ball c (13/8)) z = divisor f (closedBall c (13/8)) z := by
            rw [hA.divisor_apply hz', hB.divisor_apply hz]
          rw [he]
          by_cases h : f z = 0
          · exact mul_le_mul_of_nonneg_left (jensen_factor hY hw hz (hd z h)) hnn
          · rw [hA.divisor_apply hz', (hA z hz').analyticOrderAt_eq_zero.mpr h]
            simp
        · rw [locallyFinsuppWithin.apply_eq_zero_of_notMem _ hz, Int.cast_zero, zero_mul]
          exact mul_nonneg hnn hy
    _ ≤ _ := by
      rw [← finsum_mul]
      exact (mul_le_mul_of_nonneg_right hcount hy).trans_eq (by ring)

end ShellAnalysis
