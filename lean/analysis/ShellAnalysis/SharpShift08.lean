import ShellAnalysis.Vertical

/-! # Paper 1, §8.2. The variable displacement

Keep the multiplier b in Y. These identities retain the separate costs
L/Y and Y/Z³ before optimizing b. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

def sharpHeight (b x : ℝ) := b * height (1/2) x

def sharpShift (b x : ℝ) := 1/2 + 1 / sharpHeight b x

theorem sharp_height_range {b : ℝ} (hb : 0 < b) (hb' : b ≤ 1) :
    ∀ᶠ x : ℝ in atTop, 2 < sharpHeight b x ∧ sharpHeight b x ≤ height (1/2) x := by
  filter_upwards [(tendsto_scale_atTop (-(5/2))).eventually_gt_atTop (2/b),
    tendsto_log_atTop.eventually_gt_atTop 1] with x hs hl
  have he : scale (-(5/2)) x = height (1/2) x := by
    rw [scale,height,show (1:ℝ)+ -(5/2) = -(1+1/2) by norm_num,
      Real.rpow_neg (log_pos hl).le,div_inv_eq_mul]
  rw [he] at hs
  have hh : 0 < height (1/2) x := (by positivity : 0 < 2/b).trans hs
  rw [sharpHeight,mul_comm]
  exact ⟨(div_lt_iff₀ hb).mp hs,mul_le_of_le_one_right hh.le hb'⟩

theorem sharp_shift_bounds {b x : ℝ} (hy : 2 < sharpHeight b x) :
    1/2 < sharpShift b x ∧ sharpShift b x < 1 := by
  have hp : 0 < sharpHeight b x := by linarith
  have hi : 1 / sharpHeight b x < 1/2 :=
    (div_lt_div_iff₀ hp (by norm_num : (0:ℝ) < 2)).mpr (by linarith)
  unfold sharpShift
  constructor <;> linarith [one_div_pos.mpr hp]

theorem sharp_shift_power {b x : ℝ} (hb : 0 < b) (hx : 0 < x) (hl : 1 < log x) :
    x ^ sharpShift b x = √x * exp (1/b * scale (1/2) x) := by
  have hz := log_pos hl
  have hL := zero_lt_one.trans hl
  have hp : 0 < height (1/2) x := by unfold height; positivity
  have he : log x * (1 / sharpHeight b x) = 1/b * scale (1/2) x := by
    rw [sharpHeight,mul_one_div,div_eq_iff (by positivity : b * height (1/2) x ≠ 0),
      ← scale_mul_height (τ := 1/2) hl]
    field_simp
  rw [sharpShift,sqrt_eq_rpow,rpow_def_of_pos hx,rpow_def_of_pos hx,mul_add,he,exp_add]

theorem sharp_budget {x : ℝ} (hl : 1 < log x) (b : ℝ) :
    sharpHeight b x / (log (log x))^3 = b * scale (1/2) x := by
  have hz := log_pos hl
  have he : (log (log x))^3 =
      (log (log x))^(1+(1/2:ℝ)) * (log (log x))^(1+(1/2:ℝ)) := by
    rw [← rpow_add hz,show (1:ℝ)+1/2+(1+1/2) = (3:ℕ) by norm_num,rpow_natCast]
  rw [sharpHeight,height,scale,he]
  field_simp

end ShellAnalysis.V08
