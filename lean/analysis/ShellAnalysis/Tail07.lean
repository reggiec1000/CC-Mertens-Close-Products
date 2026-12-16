import ShellAnalysis.Budget07
import ShellAnalysis.Tail

/-! The capped gain min(V,cξ) already suffices for the order in v0.7 §8.
The first level, the bin widths and the log of the number of bins are included.
The optimized coefficient is separate. -/
noncomputable section
namespace ShellAnalysis.V07
open Real Filter MeasureTheory Set

def cost (c D : ℝ) := (2 + 1/c) * exp (D+3) * (3:ℝ)^(2+2*(1/2:ℝ)) + 36

/-- For ξ ≤ 2J, either the linear gain pays for ξ, or exp V = J does. -/
theorem gain_bound {c H J m : ℝ} (hc : 0 < c) (hh : 0 < H) (hj : 0 < J)
    (hu : m ≤ 2*H/J) :
    m*J^2/H ≤ (2+1/c) * exp (gain c H J m) := by
  have hh' := (le_div_iff₀ hj).mp hu
  unfold gain
  rcases le_total (log J) (c*(m*J^2/H)) with h|h
  · rw [min_eq_left h, exp_log hj]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right
      (show (2:ℝ) ≤ 2+1/c by linarith [one_div_pos.mpr hc]) hj.le)
    rw [div_le_iff₀ hh]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hj.le]
  · rw [min_eq_right h]
    have he := add_one_le_exp (c * (m*J^2/H))
    have h' : m*J^2/H ≤ 1/c * exp (c*(m*J^2/H)) := by
      rw [one_div, inv_mul_eq_div, le_div_iff₀ hc]
      linarith
    exact h'.trans (mul_le_mul_of_nonneg_right (by linarith) (exp_pos _).le)

theorem log_cost {c D H J m Y : ℝ} (hc : 0 < c) (hh : 0 < H) (hj : 0 < J)
    (hm : 0 ≤ m) (hu : m ≤ 2*H/J) (hj1 : 1 ≤ J) (hy : 0 < Y) (hl : D+3 ≤ log J) :
    m * (max (log (Y/H)) 0 - (log J + gain c H J m - (D+3))) ≤
      (2+1/c) * exp (D+3) * (Y / J^(3:ℝ)) := by
  have hg : 0 ≤ gain c H J m := by
    exact le_min (log_nonneg hj1) (by positivity)
  have h := log_bin_le hy hh hm (show 0 ≤ m/H by positivity)
    (div_mul_cancel₀ m hh.ne').symm.le
    (show 0 ≤ log J + gain c H J m - (D+3) by linarith)
  refine h.trans ?_
  rw [neg_sub, exp_sub, exp_add (log J), exp_log hj,
    show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, rpow_natCast]
  have h' := mul_le_mul_of_nonneg_right (gain_bound hc hh hj hu)
    (show 0 ≤ exp (D+3)*Y/(J^3 * exp (gain c H J m)) by positivity)
  convert h' using 1 <;> field_simp <;> ring_nf

/-- The specific tail at the levels used by the contour. -/
def Block (c D x T : ℝ) : Prop :=
  let H := log T
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  let B := levels (log x) (log (log x)) H m₀ (1/2)
  (∀ t ∈ Icc T (2*T), zetaLog (shift (1/2) x) t ≤ B n) ∧
  ∀ j < n, (volume.restrict (Icc T (2*T))).real {t | B j < zetaLog (shift (1/2) x) t}
    ≤ T * exp (-rate c D H ((m₀ : ℝ)+j))

theorem level_bounds {c D L Z H J m₀ : ℝ} (n : ℕ) (hc : 0 < c)
    (hL : 0 < L) (hz : Z = log L) (hZ : 3 ≤ Z) (hJ : Z/3 ≤ J)
    (hH : 1 ≤ H) (hh : H ≤ 3*L) (hj0 : J = log H) (hlarge : D+3 ≤ log J)
    (hscale : Z ≤ √L/Z^(1+(1/2:ℝ))) (hsmall : L^(1/3 : ℝ)*Z ≤ √L/Z^(1+(1/2:ℝ)))
    (hm₀ : 1 ≤ m₀) (hstart : m₀ ≤ 2*H^(1/3 : ℝ)) (hend : m₀ + n ≤ 2*H/J) :
    let B := levels L Z H m₀ (1/2)
    let A := cost c D * (√L / Z^(1+(1/2:ℝ)))
    (∀ j < n, B j ≤ B (j+1)) ∧ B 0 ≤ A ∧
    (∀ j < n, B (j+1) - rate c D H (m₀+j) ≤ A) ∧
    A + log ((n : ℝ)+1) ≤ (cost c D + 3) * (√L / Z^(1+(1/2:ℝ))) := by
  let Y := √L * Z^(1+(1/2:ℝ))
  let R := max (log (Y/H)) 0
  have hr : R ≤ 2*Z := log_shift_le hL hZ hz hH le_rfl
  have hnat (i : ℕ) : 0 ≤ (i : ℝ) := by positivity
  have hz' : 0 < Z := by linarith
  have hj : 1 ≤ J := by linarith
  have hlim : m₀+n ≤ 6*L := by
    have := div_le_self (show 0 ≤ 2*H by linarith) hj
    linarith
  have hu (m : ℝ) (hm : 0 < m) (h : m ≤ m₀+n) : log m ≤ 3*Z := by
    have hl := log_le_log hm (h.trans hlim)
    rw [log_mul (by norm_num) hL.ne'] at hl
    linarith [log_le_sub_one_of_pos (show 0 < (6 : ℝ) by norm_num)]
  have hidx (j : ℕ) (hj : j < n) : m₀+j+1 ≤ m₀+n := by
    have : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith
  have hs (j : ℕ) (hj : j < n) :=
    threshold_step (m := m₀+j) (by linarith [hnat j]) hZ
      (hu _ (by linarith [hnat j]) (hidx j hj)) (show 0 ≤ R from le_max_right _ _) hr
  have ht : 0 ≤ √L / Z^(1+(1/2:ℝ)) := by linarith
  have hc' : 36 ≤ cost c D := le_add_of_nonneg_left (by positivity)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [levels, Nat.cast_succ, ← add_assoc]
    exact (hs j hj).1
  · have hb := hu m₀ (by linarith) (by linarith [hnat n])
    simp only [levels, Nat.cast_zero, add_zero]
    calc
      _ ≤ m₀ * (6*Z) := mul_le_mul_of_nonneg_left
        (show log m₀ + R + 3 ≤ 6*Z by linarith) (by linarith)
      _ ≤ (6*L^(1/3 : ℝ)) * (6*Z) :=
        mul_le_mul_of_nonneg_right (start_size hL hH hh hstart) (by linarith)
      _ = 36 * (L^(1/3 : ℝ) * Z) := by ring
      _ ≤ _ := mul_le_mul hc' hsmall (by positivity) (by linarith)
  · intro j hjn
    have hu' : m₀+j ≤ 2*H/J := by linarith [hidx j hjn]
    have hcost := log_cost hc (zero_lt_one.trans_le hH) (zero_lt_one.trans_le hj)
      (by linarith [hnat j]) hu' hj (show 0 < Y by unfold Y; positivity) hlarge
    have h₂ := mul_le_mul_of_nonneg_left
      (bin_scale_le (L := L) (τ := 1/2) (p := 3) hZ hJ (by norm_num) (by norm_num))
      (show 0 ≤ (2+1/c) * exp (D+3) by positivity)
    simp only [levels, Nat.cast_succ, ← add_assoc, rate, ← hj0]
    dsimp only [R, Y] at *
    unfold cost
    linarith only [hcost, h₂, (hs j hjn).2, hscale, ht]
  · have hlog := hu ((n : ℝ)+1) (by positivity) (by linarith)
    linarith

theorem eventual_input {c D B : ℝ} (hc : 0 < c) (hb : cost c D + 3 ≤ B) :
    ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2),
      Block c D x T → TailInput (shift (1/2) x) T (B * scale (1/2) x) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  obtain ⟨H₀, hg⟩ := eventually_atTop.mp eventually_gap
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hz.eventually_ge_atTop 3,
    hz.eventually_ge_atTop (3 * exp (D+3)), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop H₀, eventually_loglog_le_scale (1/2), eventually_low_le_scale (1/2)]
    with x hL hZ hC hlo hgap hs hsmall
  intro T hT
  have hpos : 0 < lowHeight x := exp_pos _
  have hH := Real.log_le_log hpos hT.1
  rw [lowHeight, Real.log_exp] at hH
  have hJ : log (log x)/3 ≤ log (log T) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hL _) hH
    rw [Real.log_rpow hL] at h
    linarith
  have hh := Real.log_le_log (hpos.trans_le hT.1) hT.2
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  have hlarge := (Real.le_log_iff_exp_le (show 0 < log (log T) by linarith)).mpr
    (show exp (D+3) ≤ log (log T) by linarith)
  intro hraw
  let H := log T
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  obtain ⟨hm, hstart, he⟩ := end_levels (hlo.trans hH) (by linarith) (hg _ (hgap.trans hH))
  obtain ⟨hmono, hbase, hstep, htotal⟩ :=
    level_bounds n hc hL rfl hZ hJ (hlo.trans hH) (by linarith) rfl hlarge hs hsmall hm hstart he
  exact ⟨levels (log x) (log (log x)) H m₀ (1/2), fun j => rate c D H ((m₀:ℝ)+j), n,
    cost c D * scale (1/2) x, hmono, hraw.1, hraw.2, hbase, hstep,
    htotal.trans (mul_le_mul_of_nonneg_right hb (show 0 ≤ scale (1/2) x by linarith))⟩

end ShellAnalysis.V07
