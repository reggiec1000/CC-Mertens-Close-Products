import ShellAnalysis.JensenLower
import ShellAnalysis.LineShift

/-! Apply the local Poisson–Jensen bound to (s−1)ζ(s) on a disk centered at
2+it. The point on the shifted line is at least 1/Y from every zero by RH.
The pole removal costs at most log (2+|t|) on returning to ζ itself. -/

noncomputable section
namespace ShellAnalysis
open Real Metric

theorem inverse_log_bound (rh : RiemannHypothesis) {C t Y : ℝ} (hC : 1 ≤ C)
    (hY : 2 < Y) (hroot : 1 ≤ C * ‖riemannZeta₁ (vertical 2 t)‖)
    (hmax : ∀ z ∈ closedBall (vertical 2 t) (7/4), ‖riemannZeta₁ z‖ ≤ C * (2+|t|)^2) :
    zetaLog (1/2+1/Y) t ≤ log (2+|t|) +
      (25 + log (4*Y) / log (14/13)) * log (C^2 * (2+|t|)^2) := by
  let σ := 1/2 + 1/Y
  let w := vertical σ t
  let c := vertical 2 t
  have hC₀ := zero_lt_one.trans_le hC
  have hY₀ : 0 < Y := by linarith
  have hσ : 1/2 < σ := lt_add_of_pos_right _ (one_div_pos.mpr hY₀)
  have hσ' : σ < 1 := by
    have : 1 / Y < 1 / 2 := (div_lt_div_iff₀ hY₀ (by norm_num)).mpr (by linarith)
    unfold σ
    linarith
  have hdist : ‖w-c‖ ≤ 3/2 := by
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [w, c, Complex.sub_re, vertical_re, Complex.sub_im, vertical_im,
      sub_self, abs_zero, add_zero, abs_of_neg (show σ-2 < 0 by linarith)]
    linarith
  have hsep : ∀ z : ℂ, riemannZeta₁ z = 0 → 1/Y ≤ ‖w-z‖ := by
    intro z hz
    have hre : z.re ≤ 1/2 := le_of_not_gt (fun h => regular_zeta_ne_zero rh h hz)
    refine le_trans ?_ (Complex.re_le_norm _)
    rw [Complex.sub_re, show w.re = 1/2+1/Y from vertical_re σ t]
    linarith
  have hw : w ≠ 1 := vertical_ne_one hσ'.ne t
  have hw₀ : riemannZeta₁ w ≠ 0 := regular_zeta_ne_zero rh (by simpa [w] using hσ)
  have hc : riemannZeta₁ c ≠ 0 := regular_zeta_ne_zero rh (by norm_num [c])
  have hM : 1 ≤ C * (2+|t|)^2 :=
    one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ (by linarith [abs_nonneg t]))
  have ha : AnalyticOnNhd ℂ riemannZeta₁ (closedBall c (7/4)) :=
    fun z _ => differentiable_riemannZeta₁.analyticAt z
  have hj := jensen_lower hM (by linarith : 1 ≤ Y) ha hc hmax hdist hsep
  have hlog : log (C * (2+|t|)^2 / ‖riemannZeta₁ c‖) ≤ log (C^2 * (2+|t|)^2) := by
    have hcn := norm_pos_iff.mpr hc
    apply log_le_log (by positivity)
    rw [div_le_iff₀ hcn]
    have hroot' : 1 ≤ C * ‖riemannZeta₁ c‖ := hroot
    linarith only [mul_le_mul_of_nonneg_left hroot' (zero_le_one.trans hM)]
  have hsub : log ‖w - 1‖ ≤ log (2+|t|) := by
    apply log_le_log (norm_pos_iff.mpr (sub_ne_zero.mpr hw))
    apply (Complex.norm_le_abs_re_add_abs_im _).trans
    simp only [w, Complex.sub_re, vertical_re, Complex.one_re, Complex.sub_im, vertical_im,
      Complex.one_im, sub_zero, abs_of_neg (sub_neg.mpr hσ')]
    linarith
  have hy' := log_nonneg (show 1 ≤ 4*Y by linarith)
  have hr := log_pos (by norm_num : (1:ℝ) < 14/13)
  change -log ‖riemannZeta w‖ ≤ _
  rw [riemannZeta_eq_inv_sub_mul hw, norm_mul, norm_inv,
    log_mul (inv_ne_zero (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hw))) (norm_ne_zero_iff.mpr hw₀),
    log_inv, neg_add_rev, neg_neg, add_comm]
  exact add_le_add hsub (hj.trans (mul_le_mul_of_nonneg_left hlog (by positivity)))

end ShellAnalysis
