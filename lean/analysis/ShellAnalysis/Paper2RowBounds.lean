import ShellAnalysis.Paper2Data

/-! # Paper 2, §3.2. Uniform losses for the row and projection bounds

Write R for the loss in the modulus estimates and X for its enlargement
when taking the inverse power 1/l. The factor 2R⁴ for the selected rows
costs at most R⁵. Eliminate the row size by squaring this inequality.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real

private theorem row_square {H J R : ℝ} (hh : 0 < H) (hj : 0 ≤ J)
    (hr : 2 ≤ R) (hs : H ≤ (2*(R^2)^2)*J) : H^2 ≤ R^10 * J^2 := by
  have h : H ≤ R^5 * J := by
    refine hs.trans (mul_le_mul_of_nonneg_right ?_ hj)
    linarith only [mul_le_mul_of_nonneg_right hr (sq_nonneg (R^2))]
  exact (pow_le_pow_left₀ hh.le h 2).trans_eq (by ring)

theorem divisor_scale {H J g R X l : ℝ} (hh : 0 < H) (hj : 0 ≤ J)
    (hg : 0 ≤ g) (hr : 2 ≤ R) (hx : R ≤ X) (hl : 0 < l) (hw : R^11 ≤ X^l)
    (hs : H ≤ (2*(R^2)^2)*J) (hc : J^2 * g^l ≤ R * H^2) : g ≤ X := by
  have hx0 : 0 ≤ X := by linarith
  apply (rpow_le_rpow_iff hg hx0 hl).mp
  refine le_trans ?_ hw
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  calc
    _ ≤ R^10 * J^2 * g^l := mul_le_mul_of_nonneg_right
      (row_square hh hj hr hs) (rpow_nonneg hg _)
    _ = R^10 * (J^2 * g^l) := mul_assoc _ _ _
    _ ≤ R^10 * (R * H^2) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem projection_scale {H J p z R X : ℝ} (hh : 0 < H) (hj : 0 ≤ J)
    (hp : 0 ≤ p) (hz : 0 ≤ z) (hr : 2 ≤ R) (hx : R ≤ X)
    (hs : H ≤ (2*(R^2)^2)*J) (hc : J^2 * z ≤ p * (R * H^2)) :
    z ≤ X^11 * p := by
  have hr0 : 0 ≤ R := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hx 11) hp)
  apply le_of_mul_le_mul_left _ (pow_pos hh 2)
  calc
    _ ≤ R^10 * J^2 * z := mul_le_mul_of_nonneg_right (row_square hh hj hr hs) hz
    _ = R^10 * (J^2 * z) := mul_assoc _ _ _
    _ ≤ R^10 * (p * (R * H^2)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = _ := by ring

theorem image_scale {N m u g R X : ℝ} (hn : 0 < N) (hm : 0 ≤ m)
    (hu : 0 ≤ u) (hg : 0 ≤ g) (hr : 2 ≤ R) (hx : R ≤ X) (hgg : g ≤ X)
    (hs : N ≤ (2*(R^2)^2)*m) (hc : m^2 ≤ u*g*(R*N)) :
    N ≤ X^12 * u := by
  have hr0 : 0 ≤ R := by linarith
  have hp := mul_le_mul (pow_le_pow_left₀ hr0 hx 11) hgg hg (pow_nonneg (hr0.trans hx) 11)
  apply le_of_mul_le_mul_left _ hn
  calc
    N*N = N^2 := (sq _).symm
    _ ≤ R^10 * m^2 := row_square hn hm hr hs
    _ ≤ R^10 * (u*g*(R*N)) := mul_le_mul_of_nonneg_left hc (by positivity)
    _ = R^11*g*(N*u) := by ring
    _ ≤ X^11*X*(N*u) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

theorem sum_scale {N H a d e R X : ℝ} (hn : 0 < N) (hh : 0 < H) (he : 0 ≤ e)
    (hr : 2 ≤ R) (hx : R ≤ X) (ha : N*H ≤ a*R) (hd : a ≤ 2*N*d)
    (hs : e*d ≤ (N*H)*R) : e ≤ X^3*N := by
  have hr0 : 0 ≤ R := by linarith
  have hp := mul_le_mul hr le_rfl (sq_nonneg R) hr0
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr0 hx 3) hn.le)
  apply le_of_mul_le_mul_left _ (mul_pos hn hh)
  calc
    _ ≤ a*R*e := mul_le_mul_of_nonneg_right ha he
    _ ≤ 2*N*d*R*e := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hr0) he
    _ = 2*N*R*(e*d) := by ring
    _ ≤ 2*N*R*((N*H)*R) := mul_le_mul_of_nonneg_left hs (by positivity)
    _ = 2*R^2 * (N*H*N) := by ring
    _ ≤ R*R^2 * (N*H*N) := mul_le_mul_of_nonneg_right hp (by positivity)
    _ = _ := by ring

end ShellAnalysis.Paper2
