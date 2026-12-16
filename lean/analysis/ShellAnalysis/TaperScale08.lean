import ShellAnalysis.ShiftScale08
import ShellAnalysis.JointNearby08

/-! # Paper 1, §§6–7. The range of the tapered majorant

All constants are fixed before the height H. The compact conditions
give a=H/m ≥ 10 log H and log(Y/H) ≤ d log m for any fixed d>0.
-/
namespace ShellAnalysis.V08
open Real Filter Set

theorem taper_scale {l u d : ℝ} (hl : 0 < l) (hd : 0 < d) :
    ∀ᶠ H : ℝ in atTop, ∀ m Y : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Icc l u →
      Y/(H*log H) ∈ Icc l u →
      let a := H/m
      0 < H ∧ 1 ≤ log H ∧ 10 ≤ log m ∧ 1 ≤ m ∧ 1 ≤ a ∧
      2*π ≤ a ∧ a ≤ H^(2/3:ℝ) ∧ a ≤ H ∧ 0 < Y ∧
      (1/Y)*a ≤ d ∧ (1/Y)*a ≤ 1/2 ∧ log (1/(1/Y)) ≤ 10*a ∧
      log (1/((1/Y)*a)) ≤ (1+d)*log m ∧
      max (log (1/((1/Y)*a))) 0 ≤ 2*log H ∧
      log (1/((1/Y)*a)) = log m + log (Y/H) := by
  filter_upwards [shift_scale (K := 1) (u := u) (C := 1) hl (by norm_num : (0:ℝ) < 1/10) le_rfl,
    tendsto_log_atTop.eventually_ge_atTop (1/(d*l)),
    tendsto_log_atTop.eventually_ge_atTop (2/l),
    tendsto_log_atTop.eventually_ge_atTop u,
    tendsto_log_atTop.eventually_ge_atTop (2*π),
    tendsto_log_atTop.eventually (shift_log_cost hd),
    tendsto_log_atTop.eventually (shift_log_cost (by norm_num : (0:ℝ) < 1))]
    with H hs h₁ h₂ h₃ hπ hlog hlog'
  intro m Y hm hξ hy a
  have s := (hs m hm hξ).1
  have hh := (exp_pos _).trans_eq s.height
  have hj : 1 ≤ log H := by linarith only [s.large]
  have hj₀ := zero_lt_one.trans_le hj
  have hm₀ := (rpow_pos_of_pos hh _).trans_le hm
  have hum := log_le_log (rpow_pos_of_pos hh _) hm
  rw [log_rpow hh] at hum
  have hu : 10 ≤ log m := by linarith only [hum,s.large]
  have hm₁ : 1 ≤ m := by
    rw [← exp_log hm₀]
    exact one_le_exp_iff.mpr (by linarith only [hu])
  have ha : 1 ≤ a := by unfold a; linarith only [hj,s.room]
  have ha₀ := zero_lt_one.trans_le ha
  have ha' : a ≤ H := div_le_self hh.le hm₁
  have hY := (le_div_iff₀ (mul_pos hh hj₀)).mp hy.1
  have hy₀ := (mul_pos hl (mul_pos hh hj₀)).trans_le hY
  have hy₁ : Y/H ≤ log H * log H := by
    apply (div_le_iff₀ hh).mpr
    linarith only [(div_le_iff₀ (mul_pos hh hj₀)).mp hy.2,
      mul_le_mul_of_nonneg_right h₃ (mul_pos hh hj₀).le]
  have hratio := log_le_log (div_pos hy₀ hh) hy₁
  rw [log_mul hj₀.ne' hj₀.ne'] at hratio
  have hylog : log Y ≤ 2*log H := by
    rw [log_div hy₀.ne' hh.ne'] at hratio
    linarith only [hratio,hlog',hj]
  have hid : log (1/((1/Y)*a)) = log m + log (Y/H) := by
    have heq : 1/((1/Y)*a) = m*(Y/H) := by unfold a; field_simp
    rw [heq,log_mul hm₀.ne' (by positivity)]
  have haY : (1/Y)*a = a/Y := by ring
  refine ⟨hh,hj,hu,hm₁,ha,?_,?_,ha',hy₀,?_,?_,?_,?_,?_,hid⟩
  · unfold a
    linarith only [hπ,s.room,hj]
  · refine (div_le_div_of_nonneg_left hh.le (by positivity) hm).trans_eq ?_
    rw [div_eq_iff (by positivity),← rpow_add hh,show (2/3:ℝ)+1/3 = 1 by norm_num,rpow_one]
  · rw [haY,div_le_iff₀ hy₀]
    linarith only [ha',mul_le_mul_of_nonneg_left hY hd.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ (mul_pos hd hl)).mp h₁) hh.le]
  · rw [haY,div_le_iff₀ hy₀]
    linarith only [ha',hY,mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp h₂) hh.le]
  · rw [one_div,one_div,inv_inv]
    unfold a
    linarith only [s.room,hylog,hj]
  · rw [hid]
    linarith only [hratio,hlog,mul_le_mul_of_nonneg_left hum hd.le,mul_pos hd hj₀]
  · rw [haY,one_div,inv_div]
    exact max_le ((log_le_log (div_pos hy₀ ha₀) (div_le_self hy₀.le ha)).trans hylog)
      (by positivity)

end ShellAnalysis.V08
