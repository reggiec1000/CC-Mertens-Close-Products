import ShellAnalysis.UniformBand

/-! A dyadic piece that can reach its assigned threshold satisfies all
the range restrictions in §3.4. No concentration estimate is used here. -/
noncomputable section
namespace ShellAnalysis
open Real Filter

structure HighRange (C H : ℝ) : Prop where
  hc : 0 < C
  hh : 1 < H
  hj : 2 ≤ log H
  hv : 1 ≤ log (log H)
  thin : 1000 * log (log H) ≤ log H
  large : 240 * C ≤ log (log H) ^ 3

theorem eventual_high_range {C : ℝ} (hc : 0 < C) :
    ∀ᶠ H : ℝ in atTop, HighRange C H := by
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have h := tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1/1000 by norm_num))
  filter_upwards [eventually_gt_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (240*C), h] with H hh hj hv hl hu
  have hv₀ := zero_lt_one.trans_le hv
  have hj₀ := log_pos hh
  refine ⟨hc, hh, hj, hv, ?_, hl.trans (le_self_pow₀ hv (by decide))⟩
  simp only [rpow_one, Real.norm_of_nonneg hv₀.le, Real.norm_of_nonneg hj₀.le] at hu
  linarith

namespace HighRange
variable {C H s R m : ℝ} {P : ℕ}

theorem reach (h : HighRange C H) (hp : 16 ≤ P) (hm : 0 < m)
    (hl : H / (log H)^(3/2:ℝ) ≤ m)
    (ha : (H/m)/4 ≤ log P) (ha' : log P ≤ H/m)
    (hx : m / (C * log (log H)^2 * (log P / log H)) < 24 * √(P:ℝ) / log P)
    (hs : s < 1/2) (hsup : BandSupply H s R) (hbig : BandSupply H 2 R) :
    let t := if log H/log P < 0.4 then (2:ℝ) else s
    Nonempty (Band P ⌊(1+t*log (log H)/log H)*H/log P⌋₊ (exp H) R) := by
  have hp1 : 1 < (P:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hp0 := zero_lt_one.trans hp1
  have hc := h.hc
  have ha₀ := log_pos hp1
  have hh := zero_lt_one.trans h.hh
  have hj := log_pos h.hh
  have hv := zero_lt_one.trans_le h.hv
  have hlow : 1/(2*√(log H)) ≤ log H/log P := by
    have hh' := (div_le_iff₀ (by positivity)).mp hl
    rw [show (3/2:ℝ) = 1/2+1 by norm_num, rpow_add_one hj.ne', ← sqrt_eq_rpow] at hh'
    have hu : H/m ≤ √(log H)*log H := by rw [div_le_iff₀ hm]; linarith only [hh']
    rw [div_le_div_iff₀ (by positivity) ha₀]
    linarith only [ha'.trans hu, show 0 < log P from ha₀]
  dsimp only
  split
  next hk =>
    have hcut : 5*log (log H)/log H ≤ 0.1 := (div_le_iff₀ hj).mpr (by linarith [h.thin])
    exact hbig P hp hlow (by linarith) (.inl hk) (.inl (by linarith))
  next hk =>
    have hk' := (le_div_iff₀ ha₀).mp (le_of_not_gt hk)
    have hmj : H ≤ 10 * m * log H := by
      have : H/m ≤ 10 * log H := by linarith only [ha, hk']
      linarith only [(div_le_iff₀ hm).mp this]
    have hx' : m * log H < 24 * √(P:ℝ) * C * log (log H)^2 := by
      field_simp at hx
      linarith only [hx]
    have hroot : H / log (log H)^5 ≤ √(P:ℝ) := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hmj, hx', mul_le_mul_of_nonneg_left h.large
        (show 0 ≤ √(P:ℝ)*log (log H)^2 by positivity)]
    apply hsup P hp hlow _ (.inr hs) (.inr hroot)
    have hlog := log_le_log (by positivity) hroot
    rw [log_div hh.ne' (by positivity), log_pow, log_sqrt hp0.le] at hlog
    norm_num at hlog
    rw [div_le_iff₀ ha₀]
    linarith only [hlog, h.thin, log_le_sub_one_of_pos hv, hj]

end HighRange
end ShellAnalysis
