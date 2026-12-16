import ShellAnalysis.Paper2Smooth

/-! # Paper 2. A uniform exponent range for smooth numbers

If the smoothness exponent belongs to a fixed compact interval above
one, the counting exponent stays away from both zero and one. The
margin depends only on that interval, even when the allowed divisor
loss is chosen later. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter

theorem smooth_range_wide {l u : ℝ} (hl : 1 < l) (hlu : l ≤ u) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1/2 ∧ ∀ η : ℝ, 0 < η → ∀ᶠ X : ℝ in atTop, ∀ P : ℝ,
      0 < P → l ≤ log P / log (log X) → log P / log (log X) ≤ u →
      1 < P ∧ P ≤ X^η ∧ t ≤ 1-log (log X)/log P ∧ 1-log (log X)/log P ≤ 1-t := by
  have hl₀ := zero_lt_one.trans hl
  have hu₀ := hl₀.trans_le hlu
  have hgap : 0 < 1-1/l := sub_pos.mpr ((div_lt_one hl₀).mpr hl)
  let t := min (1/2) (min (1-1/l) (1/u))
  have htl : t ≤ 1-1/l := (min_le_right _ _).trans (min_le_left _ _)
  have htu : t ≤ 1/u := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨t,by unfold t; positivity,min_le_left _ _,?_⟩
  intro η he
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 1, eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually (isLittleO_log_id_atTop.bound (show 0 < η/u by positivity))]
    with X hL hX hsmall
  have hll := log_pos hL
  have hlog := zero_lt_one.trans hL
  simp only [id_eq, Real.norm_of_nonneg hlog.le, Real.norm_of_nonneg hll.le] at hsmall
  rw [div_mul_eq_mul_div,le_div_iff₀ hu₀] at hsmall
  intro P hp hlo hhi
  have hlo' := (le_div_iff₀ hll).mp hlo
  have hhi' := (div_le_iff₀ hll).mp hhi
  have hp₀ := (mul_pos hl₀ hll).trans_le hlo'
  refine ⟨(log_pos_iff hp.le).mp hp₀,?_,htl.trans ?_,sub_le_sub_left (htu.trans ?_) _⟩
  · rw [Real.rpow_def_of_pos hX,← Real.log_le_iff_le_exp hp]
    linarith only [hsmall,hhi']
  · apply sub_le_sub_left
    rw [div_le_div_iff₀ hp₀ hl₀,one_mul,mul_comm]
    exact hlo'
  · rw [div_le_div_iff₀ hu₀ hp₀,one_mul,mul_comm (log (log X))]
    exact hhi'

end ShellAnalysis.Paper2
