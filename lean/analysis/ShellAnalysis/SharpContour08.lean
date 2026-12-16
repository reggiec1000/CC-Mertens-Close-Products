import ShellAnalysis.SharpShift08
import ShellAnalysis.Contour

/-! # Paper 1, §8.2. The contour at a scaled height

For b ≤ 1 the new horizontal intervals are contained in the old ones.
The Jensen bound is applied with the actual Y, then enlarged using
monotonicity of its explicit logarithmic cost. No monotonicity of ζ
along a horizontal segment is required. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

theorem sharp_contour (rh : RiemannHypothesis) (h21 : Lemma21)
    {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n:ℝ)+1/2) →
      |mertens x| ≤ C + ∫ t in Icc 0 (x^2), ‖perron x (sharpShift b x) t‖ := by
  obtain ⟨B,hB⟩ := Truncation.truncated
  refine ⟨B+1,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),sharp_height_range hb hb',
    eventual_horizontal h21 (1/2) (by norm_num) le_rfl] with x hx hy hh
  intro hhalf
  obtain ⟨hd,hd'⟩ := sharp_shift_bounds hy.1
  have hi : shift (1/2) x ≤ sharpShift b x :=
    add_le_add_right (one_div_le_one_div_of_le (by linarith [hy.1]) hy.2) _
  have he := shift_bound rh hx hd hd' (by norm_num : (1:ℝ)<21/20) (by norm_num)
    (fun v hv => hh v ⟨hi.trans hv.1,hv.2⟩)
  have h := hB x hx hhalf
  rw [← Real.norm_eq_abs, ← Complex.norm_real, add_assoc]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add h he)

theorem sharp_low (rh : RiemannHypothesis) {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∃ D : ℝ, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 (lowHeight x),
      invZeta (sharpShift b x) t ≤ exp (D * (log x ^ (1/3:ℝ) * log (log x))) := by
  obtain ⟨C,hC,hz⟩ := zeta_disk_bounds
  obtain ⟨D,hD⟩ := low_parameters hC (1/2) (by norm_num) le_rfl
  refine ⟨D,?_⟩
  filter_upwards [hD,sharp_height_range hb hb'] with x hx hy
  intro t ht
  obtain ⟨hd,hd'⟩ := sharp_shift_bounds hy.1
  have hpos : 0 < sharpHeight b x := by linarith [hy.1]
  have he : exp (zetaLog (sharpShift b x) t) = invZeta (sharpShift b x) t := by
    rw [zetaLog,exp_neg,exp_log (norm_pos_iff.mpr (zeta_vertical_ne_zero rh hd hd'.ne t)),
      invZeta]
  rw [← he]
  apply exp_le_exp.mpr
  refine (inverse_log_bound rh hC hy.1 (hz t).1 (hz t).2).trans
    (le_trans ?_ (hx t ht).2)
  have hlog : log (4 * sharpHeight b x) ≤ log (4 * height (1/2) x) :=
    log_le_log (by positivity) (mul_le_mul_of_nonneg_left hy.2 (by norm_num))
  have hn : 0 ≤ log (C^2 * (2+|t|)^2) :=
    log_nonneg (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (one_le_pow₀ (by linarith [abs_nonneg t])))
  exact add_le_add_right (mul_le_mul_of_nonneg_right (add_le_add_right
    (div_le_div_of_nonneg_right hlog (log_pos (by norm_num : (1:ℝ)<14/13)).le) _) hn) _

end ShellAnalysis.V08
