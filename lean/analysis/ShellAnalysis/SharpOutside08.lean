import ShellAnalysis.SharpLevels08
import ShellAnalysis.SharpCap08
import ShellAnalysis.Budget07

/-! # Paper 1, §8.1. Outside the central rectangle

The logarithmic threshold already includes the profile cost A. A bin
whose excess over the capped rate exceeds δY/(4Z³) must have Y > H.
Then the excess has the normalized form used in capped_localize, with
a factor at most 27 to pass from Z to log H.
-/
namespace ShellAnalysis.V08
open Real Filter

private theorem cost_units {δ Y Z J : ℝ} (hd : 0 < δ) (hy : 0 < Y)
    (hz : 0 < Z) (hj : Z/3 ≤ J) :
    Y/J^3 * (δ/108) ≤ δ/4 * (Y/Z^3) := by
  have hj₀ : 0 < J := by linarith only [hz,hj]
  have hc : Z^3 ≤ 27*J^3 :=
    (pow_le_pow_left₀ hz.le (by linarith only [hj] : Z ≤ 3*J) 3).trans_eq (by ring)
  calc
    _ = (δ*Y/108)/J^3 := by ring
    _ ≤ (δ*Y/4)/Z^3 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hc (mul_pos hd hy).le]
    _ = _ := by ring

private theorem normalized_cost {H Y : ℝ} (hH : 0 < H) (hj : 0 < log H)
    (hhy : H < Y) (A c D m : ℝ) :
    binHeight A Y H m - V07.cappedRate c D H m =
      Y/(log H)^3 * (m*(log H)^2/H / (Y/(H*log H)) *
        (log (Y/(H*log H)) + (2+A+D) - min (2*log (log H)) (c*(m*(log H)^2/H)))) := by
  have hy := hH.trans hhy
  have hr := log_nonneg ((one_le_div hH).mpr hhy.le)
  have hscale : Y/(log H)^3 * (m*(log H)^2/H / (Y/(H*log H))) = m := by field_simp
  have he : log (Y/(H*log H)) = log (Y/H) - log (log H) := by
    rw [show Y/(H*log H) = (Y/H)/log H by ring, log_div (div_pos hy hH).ne' hj.ne']
  rw [← mul_assoc, hscale, he, binHeight, V07.cappedRate, V07.cappedGain, max_eq_left hr]
  ring

theorem outside_cost {c D A δ : ℝ} (hc : 0 < c) (hd : 0 < δ) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ H : ℝ in atTop, ∀ Y Z m : ℝ,
      0 < Y → 0 < Z → Z/3 ≤ log H → 0 < m → m ≤ 2*H/log H →
      δ/4*(Y/Z^3) < binHeight A Y H m - V07.cappedRate c D H m →
      H < Y ∧ m*(log H)^2/H ∈ Set.Icc l u ∧ Y/(H*log H) ∈ Set.Icc l u := by
  obtain ⟨l,u,hl,hu,hlocal⟩ :=
    capped_localize (D := 2+A+D) hc (by positivity : 0 < δ/108)
  refine ⟨l,u,hl,hu,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop (2+A+D),
    tendsto_log_atTop.eventually hlocal] with H hH hj1 hlarge hloc
  intro Y Z m hy hz hj hm hm' hcost
  have hj₀ := zero_lt_one.trans_le hj1
  have hhy : H < Y := by
    by_contra! hle
    have hr := log_nonpos (div_pos hy hH).le ((div_le_one hH).mpr hle)
    have hg : 0 ≤ V07.cappedGain c H (log H) m :=
      le_min (mul_nonneg (by norm_num) (log_nonneg hj1)) (by positivity)
    have hbad : binHeight A Y H m ≤ V07.cappedRate c D H m := by
      rw [binHeight, max_eq_right hr, V07.cappedRate]
      change 2 + A + D ≤ log (log H) at hlarge
      exact mul_le_mul_of_nonneg_left (by linarith only [hlarge,hg]) hm.le
    exact hcost.not_ge ((sub_nonpos.mpr hbad).trans (by positivity))
  have hx : m*(log H)^2/H ≤ 2*log H := by
    rw [div_le_iff₀ hH]
    linarith only [mul_le_mul_of_nonneg_right ((le_div_iff₀ hj₀).mp hm') hj₀.le]
  refine ⟨hhy, hloc _ _ (by positivity) hx (by positivity) ?_⟩
  rw [normalized_cost hH hj₀ hhy] at hcost
  exact (mul_lt_mul_iff_right₀ (by positivity : 0 < Y/(log H)^3)).mp
    ((cost_units hd hy hz hj).trans_lt hcost)

end ShellAnalysis.V08
