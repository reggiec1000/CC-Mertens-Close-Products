import ShellAnalysis.SharpLevels08
import ShellAnalysis.Dispersion07

/-! # Paper 1, §8.1. Cost of a bin at the sharp edge rate -/

noncomputable section
namespace ShellAnalysis.V08
open Real

def edgeRate (v η ε H m : ℝ) :=
  m * (log m + log (log H) + 1 + log (4/v) + η*(m*(log H)^2/H) - ε)

/-- Optimize the cost on the compact interval. The rate error contributes
at most δ/32 in units of Y/(log H)³, hence at most δ/4 in units of Y/Z³. -/
theorem sharp_edge_cost {A v η ε δ H m Y Z l u : ℝ} (hv : 0 < v) (hη : 0 < η)
    (he : 0 < ε) (hd : 0 < δ) (hh : 1 < H) (hm : 0 < m) (hy : H < Y)
    (hz : 0 < Z) (hr : Z^3 ≤ 8*(log H)^3) (hl : 0 < l)
    (hξ : m*(log H)^2/H ≤ u) (hs : l ≤ Y/(H*log H)) (he' : u/l*ε ≤ δ/32) :
    binHeight A Y H m - edgeRate v η ε H m ≤
      (2*v*exp (A-1)/η + δ/4)*(Y/Z^3) := by
  let ξ := m*(log H)^2/H
  let d := Y/(H*log H)
  let a := v*exp (1+A)/4
  have hH := zero_lt_one.trans hh
  have hY := hH.trans hy
  have hJ := log_pos hh
  have ha : 0 < a := by unfold a; positivity
  have hξ₀ : 0 < ξ := by unfold ξ; positivity
  have hd₀ : 0 < d := hl.trans_le hs
  have hu : 0 < u := hξ₀.trans_le hξ
  have hratio : ξ/d ≤ u/l :=
    (div_le_div_of_nonneg_right hξ hd₀.le).trans (div_le_div_of_nonneg_left hu.le hl hs)
  have hcost : ξ/d * (log (a*d) - η*ξ + ε) ≤ a * exp (-2) / η + δ/32 := by
    rw [mul_add]
    exact add_le_add (V07.compact_cost ha hη hξ₀.le hd₀)
      ((mul_le_mul_of_nonneg_right hratio he.le).trans he')
  have hlog : log (a*d) = log (Y/H) - log (log H) + 1 + A - log (4/v) := by
    rw [log_mul ha.ne' hd₀.ne']
    unfold a d
    rw [log_div (mul_pos hv (exp_pos _)).ne' (by norm_num),
      log_mul hv.ne' (exp_pos _).ne', log_exp,
      log_div hY.ne' (mul_pos hH hJ).ne', log_mul hH.ne' hJ.ne',
      log_div hY.ne' hH.ne', log_div (by norm_num) hv.ne']
    ring
  have hscale : ξ/d * (Y/(log H)^3) = m := by
    unfold ξ d
    field_simp
  have hunit : Y/(log H)^3 ≤ 8 * (Y/Z^3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (pow_pos hJ 3) (pow_pos hz 3)]
    linarith only [mul_le_mul_of_nonneg_left hr hY.le]
  calc
    _ = ξ/d * (log (a*d) - η*ξ + ε) * (Y/(log H)^3) := by
      rw [mul_right_comm (ξ/d), hscale, hlog]
      unfold binHeight edgeRate ξ
      rw [max_eq_left (log_pos ((one_lt_div hH).mpr hy)).le]
      ring
    _ ≤ (a * exp (-2) / η + δ/32) * (Y/(log H)^3) :=
      mul_le_mul_of_nonneg_right hcost (by positivity)
    _ ≤ (a * exp (-2) / η + δ/32) * (8 * (Y/Z^3)) :=
      mul_le_mul_of_nonneg_left hunit (by positivity)
    _ = _ := by
      have hel : a * exp (-2) = v * exp (A-1)/4 := by
        unfold a
        rw [div_mul_eq_mul_div, mul_assoc, ← exp_add, show 1+A + -2 = A-1 by ring]
      rw [hel]
      ring

end ShellAnalysis.V08
