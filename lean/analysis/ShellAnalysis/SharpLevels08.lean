import ShellAnalysis.SharpShift08
import ShellAnalysis.Tail07

/-! # Paper 1, §8.1. Geometry of the shifted levels

The profile contributes an extra m(A−1) at level m. Its increment is
nonnegative and at most Z. Any fixed multiplier b > 0 is allowed.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

/-- A fixed factor b contributes only log b. Retain enough slack for
the explicit formula even at the lowest permitted block. -/
theorem scaled_height_size {b : ℝ} (hb : 0 < b) :
    ∀ᶠ x : ℝ in atTop, 2 < sharpHeight b x ∧
      log (sharpHeight b x) ≤ 2/3 * log (log x) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hratio : ∀ᶠ Z : ℝ in atTop, 10*log Z ≤ Z := by
    have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1:ℝ) by norm_num)).const_mul_left 10
    filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop (0:ℝ)] with Z hZ hp
    simp only [Real.rpow_one, Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at hZ
    exact (le_abs_self _).trans hZ
  filter_upwards [sharp_height_range (lt_min hb zero_lt_one) (min_le_right b 1),
    tendsto_log_atTop.eventually_gt_atTop 1, hz.eventually hratio,
    hz.eventually_ge_atTop (60*log b)] with x hmin hl hZ hbig
  have hL := zero_lt_one.trans hl
  have hp := log_pos hl
  constructor
  · exact hmin.1.trans_le (mul_le_mul_of_nonneg_right (min_le_left b 1)
      (show 0 ≤ height (1/2) x by unfold height; positivity))
  · rw [sharpHeight, height, log_mul hb.ne' (by positivity),
      log_mul (by positivity) (by positivity), log_sqrt hL.le, log_rpow hp]
    linarith only [hZ,hbig]

def binHeight (A Y H m : ℝ) := m * (log m + max (log (Y/H)) 0 + 2 + A)

theorem sharp_levels {A L Z H Y m₀ : ℝ} (n : ℕ) (ha : 1 ≤ A) (ha' : A ≤ Z)
    (hL : 0 < L) (hz : Z = log L) (hZ : 3 ≤ Z) (hJ : Z/3 ≤ log H)
    (hH : 1 ≤ H) (hh : H ≤ 3*L) (hy : 0 < Y) (hy' : log Y ≤ 2*Z)
    (hm₀ : 1 ≤ m₀) (hstart : m₀ ≤ 2*H^(1/3:ℝ)) (hend : m₀ + n ≤ 2*H/log H) :
    let B := fun j : ℕ => binHeight A Y H (m₀+j)
    (∀ j < n, B j ≤ B (j+1)) ∧ B 0 ≤ 42 * (L^(1/3:ℝ)*Z) ∧
    (∀ j < n, B (j+1) ≤ B j + 8*Z) ∧ log ((n:ℝ)+1) ≤ 3*Z := by
  have hH₀ := zero_lt_one.trans_le hH
  have hr : max (log (Y/H)) 0 ≤ 2*Z := by
    exact max_le ((log_le_log (div_pos hy hH₀) (div_le_self hy.le hH)).trans hy')
      (by linarith only [hZ])
  have hj : 1 ≤ log H := by linarith only [hZ,hJ]
  have hlim : m₀+n ≤ 6*L := by
    linarith only [hend, div_le_self (show 0 ≤ 2*H by positivity) hj,hh]
  have hu (m : ℝ) (hm : 0 < m) (h : m ≤ m₀+n) : log m ≤ 3*Z := by
    have hl := log_le_log hm (h.trans hlim)
    rw [log_mul (by norm_num) hL.ne'] at hl
    linarith only [hl,hz,hZ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 6)]
  have hidx (j : ℕ) (hj : j < n) : m₀+j+1 ≤ m₀+n := by
    have : (j:ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith only [this]
  have hs (j : ℕ) (hj : j < n) :=
    threshold_step (m := m₀+j) (by linarith only [hm₀,Nat.cast_nonneg (α := ℝ) j]) hZ
      (hu _ (by linarith only [hm₀,Nat.cast_nonneg (α := ℝ) j]) (hidx j hj))
      (le_max_right _ _) hr
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hjn
    simp only [binHeight, Nat.cast_succ, ← add_assoc]
    linarith only [(hs j hjn).1, ha]
  · have hm := zero_lt_one.trans_le hm₀
    have hb := hu m₀ hm (le_add_of_nonneg_right (Nat.cast_nonneg n))
    simp only [binHeight, Nat.cast_zero, add_zero]
    calc
      _ ≤ m₀ * (7*Z) := mul_le_mul_of_nonneg_left
        (by linarith only [hb,hr,ha',hZ]) hm.le
      _ ≤ (6*L^(1/3 : ℝ)) * (7*Z) :=
        mul_le_mul_of_nonneg_right (start_size hL hH hh hstart) (by linarith only [hZ])
      _ = 42 * (L^(1/3 : ℝ) * Z) := by ring
  · intro j hjn
    simp only [binHeight, Nat.cast_succ, ← add_assoc]
    linarith only [(hs j hjn).2,ha']
  · exact hu _ (by positivity) (by linarith only [hm₀])

end ShellAnalysis.V08
