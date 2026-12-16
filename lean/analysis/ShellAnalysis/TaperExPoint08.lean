import ShellAnalysis.MajorantReal08

/-! # Paper 1, Appendix A.2. A lower bound for the unused kernel mass

On α ≤ u ≤ 1/a and |za| ≥ 1, two factors in the excess over the
logarithm each exceed 1 − ua. Their product is at least 1 − 2ua.
This gives a convenient explicit multiplier after integration.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real

def taperLambda (α a : ℝ) := max 0 (log (1/(α*a))-2)

theorem taperLambda_nonneg (α a : ℝ) : 0 ≤ taperLambda α a := le_max_left _ _

theorem taperLambda_le {α a : ℝ} (hα : 0 < α) (ha : 1 ≤ a)
    (hl : log (1/α) ≤ 10*a) : taperLambda α a ≤ 10*a := by
  have ha₀ := zero_lt_one.trans_le ha
  refine max_le (by positivity) ?_
  have hd := div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 1) hα
    (le_mul_of_one_le_right hα.le ha)
  linarith only [hl,log_le_log (by positivity) hd]

def taperDiff (a z u : ℝ) :=
  (2*u/(u^2+z^2)) *
    ((1-2*exp (-(u*a))*cos (z*a)+exp (-(u*a))^2)/(1-exp (-(u*a)))^2) -
  2*u/(u^2+z^2)

theorem taperDiff_nonneg {u a : ℝ} (hu : 0 < u) (ha : 0 < a) (z : ℝ) :
    0 ≤ taperDiff a z u := by
  have hex : exp (-(u*a)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu ha))
  apply sub_nonneg.mpr
  apply le_mul_of_one_le_right (by positivity)
  apply (one_le_div (pow_pos (sub_pos.mpr hex) 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left (cos_le_one (z*a)) (exp_pos (-(u*a))).le]

private theorem taper_geometric {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1) :
    1-v ≤ v^2 * exp (-v) / (1-exp (-v))^2 := by
  have he : 0 < 1-exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr hv))
  have hlo : 1-v ≤ exp (-v) := by linarith only [add_one_le_exp (-v)]
  have hsq := pow_le_pow_left₀ he.le (by linarith only [hlo] : 1-exp (-v) ≤ v) 2
  rw [le_div_iff₀ (sq_pos_of_pos he),mul_comm (1-v)]
  exact mul_le_mul hsq hlo (sub_nonneg.mpr hv') (sq_nonneg _)

private theorem taper_lorentz {u a z : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hu' : u*a ≤ 1) (hz : 1 ≤ |z*a|) :
    1-u*a ≤ z^2/(u^2+z^2) := by
  have hsq : 1 ≤ (z*a)^2 := by
    simpa only [one_pow,sq_abs] using pow_le_pow_left₀ zero_le_one hz 2
  have hv : (u*a)^2 ≤ u*a := by
    rw [sq]
    exact mul_le_of_le_one_right (mul_pos hu ha).le hu'
  rw [le_div_iff₀ (by positivity : 0 < u^2+z^2)]
  linarith only [mul_le_mul_of_nonneg_left hsq (sq_nonneg u),
    mul_le_mul_of_nonneg_right hv (sq_nonneg z),
    show 0 ≤ u*a*u^2 by positivity]

private theorem taper_factor {u a z : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hz : 1 ≤ |z*a|) :
    taperDiff a z u = 2*u⁻¹ *
      (((u*a)^2 * exp (-(u*a)) / (1-exp (-(u*a)))^2) * (z^2/(u^2+z^2))) *
      (2*sin (z*a/2)/(z*a))^2 := by
  have he : 0 < 1-exp (-(u*a)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos hu ha)))
  have hz₀ := abs_pos.mp (zero_lt_one.trans_le hz)
  have hz' := left_ne_zero_of_mul hz₀
  have hcos : cos (z*a) = 1-2*sin (z*a/2)^2 := by
    simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)] using cos_two_mul_eq_one_sub (z*a/2)
  rw [taperDiff,hcos]
  field_simp
  ring

theorem taperDiff_lower {u a z : ℝ} (hu : 0 < u) (ha : 0 < a)
    (hu' : u*a ≤ 1) (hz : 1 ≤ |z*a|) :
    (u⁻¹-2*a) * (2*(2*sin (z*a/2)/(z*a))^2) ≤ taperDiff a z u := by
  have hgeom := taper_geometric (mul_pos hu ha) hu'
  have hlor := taper_lorentz hu ha hu' hz
  have hnn := sub_nonneg.mpr hu'
  have hprod := mul_le_mul hgeom hlor hnn (hnn.trans hgeom)
  have hlo : 1-2*(u*a) ≤ (1-u*a)*(1-u*a) := by linarith only [sq_nonneg (u*a)]
  rw [taper_factor hu ha hz]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (hlo.trans hprod) (by positivity : 0 ≤ 2*u⁻¹)) (sq_nonneg _))
  field_simp

end ShellAnalysis.V08
