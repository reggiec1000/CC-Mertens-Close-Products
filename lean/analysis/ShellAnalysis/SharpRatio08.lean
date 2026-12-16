import ShellAnalysis.SharpShift08

/-! # Paper 1, §8.1(ii). The factor eight for central bins

An upper bound on Y/(H log H) alone forces H ≥ √L eventually.
Consequently J ≥ Z/2, enough to replace 1/J³ by 8/Z³ in an upper
bound without spending any of the error allowance.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

theorem central_height_lower {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 1 < H →
      sharpHeight b x / (H*log H) ≤ u → √(log x) ≤ H := by
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop ((u/b)^2)]
    with x hx hz
  intro H hH hratio
  have hL := zero_lt_one.trans hx
  have hZ := log_pos hx
  have hH₀ := zero_lt_one.trans hH
  have hJ := log_pos hH
  have hcoef : u ≤ b * √(log (log x)) := by
    rw [mul_comm, ← div_le_iff₀ hb]
    exact le_sqrt_of_sq_le hz
  have hy : u * (√(log x) * log (log x)) ≤ sharpHeight b x := by
    rw [sharpHeight, height, rpow_add hZ, rpow_one, ← sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_right hcoef (mul_nonneg (sqrt_nonneg _) hZ.le)).trans_eq
      (by ring)
  have hbound := hy.trans ((div_le_iff₀ (mul_pos hH₀ hJ)).mp hratio)
  by_contra! hsmall
  have hlog := log_lt_log hH₀ hsmall
  rw [log_sqrt hL.le] at hlog
  have hle : log H ≤ log (log x) := by linarith only [hlog,hZ]
  exact hbound.not_gt (mul_lt_mul_of_pos_left
    ((mul_lt_mul_of_pos_right hsmall hJ).trans_le
      (mul_le_mul_of_nonneg_left hle (sqrt_nonneg _))) hu)

theorem central_ratio {b u : ℝ} (hb : 0 < b) (hu : 0 < u) :
    ∀ᶠ x : ℝ in atTop, ∀ H : ℝ, 1 < H → H ≤ 2*log x+1 →
      sharpHeight b x / (H*log H) ≤ u → (log (log x))^3 ≤ 8*(log H)^3 := by
  filter_upwards [central_height_lower hb hu, tendsto_log_atTop.eventually_gt_atTop 1]
    with x hlo hx
  intro H hH _ hratio
  have hL := zero_lt_one.trans hx
  have hlog := log_le_log (sqrt_pos.mpr hL) (hlo H hH hratio)
  rw [log_sqrt hL.le] at hlog
  have h : log (log x) ≤ 2*log H := by linarith only [hlog]
  exact (pow_le_pow_left₀ (log_pos hx).le h 3).trans_eq (by ring)

end ShellAnalysis.V08
