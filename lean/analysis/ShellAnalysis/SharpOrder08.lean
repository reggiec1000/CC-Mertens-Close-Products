import ShellAnalysis.SharpSummation08
import ShellAnalysis.SharpCoarse08

/-! # Paper 1, §8.1(i). First moment at a fixed scaled displacement

The coarse tail alone gives a finite coefficient for each fixed b > 0.
This step uses neither the sharp profile nor its edge probability estimate.
-/
namespace ShellAnalysis.V08
open Real Filter

private theorem order_cost {c D H Y Z m : ℝ} (hc : 0 < c) (hH : 0 < H)
    (hY : 0 < Y) (hZ : 3 ≤ Z) (hJ : Z/3 ≤ log H) (hD : D+3 ≤ log (log H))
    (hm : 0 ≤ m) (hu : m ≤ 2*H/log H) :
    binHeight 1 Y H m - V07.cappedRate c D H m ≤
      ((2+1/c)*exp (D+3)*27) * (Y/Z^3) := by
  have hz : 0 < Z := by linarith only [hZ]
  have hj : 1 ≤ log H := by linarith only [hZ,hJ]
  have hj₀ := zero_lt_one.trans_le hj
  have hg : V07.gain c H (log H) m ≤ V07.cappedGain c H (log H) m :=
    min_le_min (by linarith only [log_nonneg hj]) le_rfl
  have hcost := V07.log_cost hc hH hj₀ hm hu hj hY hD
  rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast] at hcost
  have hcub : Z^3 ≤ 27*(log H)^3 :=
    (pow_le_pow_left₀ hz.le (by linarith only [hJ] : Z ≤ 3*log H) 3).trans_eq (by ring)
  have hscale : Y/(log H)^3 ≤ 27 * (Y/Z^3) := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left hcub hY.le]
  rw [mul_assoc ((2+1/c)*exp (D+3)) 27]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hscale (by positivity))
  rw [binHeight, V07.cappedRate]
  linarith only [hcost,mul_le_mul_of_nonneg_left hg hm]

/-- The coarse first moment, uniformly over the height range of §8.1. -/
theorem first_moment_order (rh : RiemannHypothesis) (h21 : Lemma21)
    (h2 : V07.LongMoments) {b : ℝ} (hb : 0 < b) :
    ∃ ω : ℝ, 0 < ω ∧ FirstMomentAt b ω := by
  obtain ⟨c,D,hc,hblocks⟩ := coarse_blocks h21 h2 hb
  let ω := (2+1/c)*exp (D+3)*27
  have hw : 0 < ω := by unfold ω; positivity
  refine ⟨ω,hw,moment_of_levels rh hb (A := 1) le_rfl hw.le ?_⟩
  intro δ hd
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [hblocks, scaled_height_size hb, tendsto_log_atTop.eventually_gt_atTop 0,
    hz.eventually_ge_atTop 3, hz.eventually_ge_atTop (3*exp (D+3))] with x h hy hL hZ hlarge
  intro T ht hlo _
  have hblock := h T ht hlo
  have hH := (rpow_pos_of_pos hL _).trans_le hlo
  have hJ : log (log x)/3 ≤ log (log T) := by
    have hle := log_le_log (rpow_pos_of_pos hL _) hlo
    rw [log_rpow hL] at hle
    linarith only [hle]
  have hj : 0 < log (log T) := by linarith only [hZ,hJ]
  have hD := (le_log_iff_exp_le hj).mpr
    (show exp (D+3) ≤ log (log T) by linarith only [hlarge,hJ])
  have hY : 0 < sharpHeight b x := by linarith only [hy.1]
  have hZ₀ : 0 < log (log x) := by linarith only [hZ]
  have heq (m : ℝ) : binHeight 1 (sharpHeight b x) (log T) m =
      m * (log m + max (log (sharpHeight b x / log T)) 0 + 3) := by
    unfold binHeight
    ring
  refine ⟨by simp only [heq]; exact hblock.1,?_⟩
  intro m hm hu
  have hm' : (log T)^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hu' : (m:ℝ) ≤ 2*log T/log (log T) :=
    (Nat.cast_le.mpr hu.le).trans (Nat.floor_le (by positivity))
  refine ⟨V07.cappedRate c D (log T) m,?_,?_⟩
  · rw [heq]
    exact hblock.2 m hm' hu'
  · exact (order_cost hc hH hY hZ hJ hD (Nat.cast_nonneg _) hu').trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity))

end ShellAnalysis.V08
