import ShellAnalysis.SharpLevels08
import ShellAnalysis.SharpMoment08
import ShellAnalysis.SharpAbsorb08

/-! # Paper 1, §8.1. Summing the first moment

The rate is allowed to depend on the bin. This lets the ordinary and
sharp probability estimates be used on different parts of one block.
The cost here precedes the increment to the next level. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

def LevelControl (A Y T cost : ℝ) : Prop :=
  let H := log T
  let m₀ := ⌈H^(1/3:ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  let W := zetaLog (1/2+1/Y)
  (∀ t ∈ Icc T (2*T), W t ≤ binHeight A Y H ((m₀:ℝ)+n)) ∧
    ∀ m : ℕ, m₀ ≤ m → m < ⌊2*H/log H⌋₊ → ∃ r : ℝ,
      (volume.restrict (Icc T (2*T))).real {t | binHeight A Y H m < W t} ≤ T * exp (-r) ∧
        binHeight A Y H m - r ≤ cost

private theorem sum_bins (rh : RiemannHypothesis) {Y T cost E A : ℝ} {n m₀ : ℕ}
    (ht : 0 < T) (hy : 2 < Y) (hm : m₀ = ⌈(log T)^(1/3:ℝ)⌉₊)
    (hn : n = ⌊2*log T/log (log T)⌋₊ - m₀)
    (hb : LevelControl A Y T cost)
    (hlevels :
      let B := fun j : ℕ => binHeight A Y (log T) ((m₀:ℝ)+j)
      (∀ j < n, B j ≤ B (j+1)) ∧ B 0 ≤ E ∧
      (∀ j < n, B (j+1) ≤ B j + (E-cost))) :
    (∫ t in Icc T (2*T), exp (zetaLog (1/2+1/Y) t)) / T ≤
      exp (E + log ((n:ℝ)+1)) := by
  let B (j : ℕ) := binHeight A Y (log T) ((m₀:ℝ)+j)
  have hp : 0 < Y := by linarith
  have hs : (1:ℝ)/2 < 1/2+1/Y := lt_add_of_pos_right _ (by positivity)
  have hs' : (1:ℝ)/2+1/Y ≠ 1 := by
    have := (div_lt_div_iff₀ hp (by norm_num : (0:ℝ) < 2)).mpr
      (by linarith : 1*2 < 1*Y)
    linarith
  have he (t : ℝ) : exp (zetaLog (1/2+1/Y) t) = invZeta (1/2+1/Y) t := by
    rw [zetaLog,exp_neg,exp_log (norm_pos_iff.mpr (zeta_vertical_ne_zero rh hs hs' t)),invZeta]
  simp_rw [he]
  unfold LevelControl at hb
  dsimp only at hb
  rw [← hm, ← hn] at hb
  refine (zeta_moment_le rh hs hs' ht B (fun j => B j - cost) n E
    hlevels.1 hb.1 ?_ hlevels.2.1 ?_).2
  · intro j hj
    obtain ⟨r,hr,hcost⟩ := hb.2 (m₀+j) (by omega) (by omega)
    rw [Nat.cast_add] at hr hcost
    exact hr.trans (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
      (neg_le_neg (sub_le_comm.mp hcost))) ht.le)
  · intro j hj
    have h : B (j+1) ≤ B j + (E-cost) := hlevels.2.2 j hj
    linarith

theorem moment_of_levels (rh : RiemannHypothesis) {b A ω : ℝ} (hb : 0 < b)
    (ha : 1 ≤ A) (hw : 0 ≤ ω)
    (hc : ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop, ∀ T : ℝ, 0 < T →
      (log x)^(1/3:ℝ) ≤ log T → log T ≤ 2*log x+1 →
      LevelControl A (sharpHeight b x) T
        ((ω+δ/4) * (sharpHeight b x / (log (log x))^3))) :
    FirstMomentAt b ω := by
  intro δ hd
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  obtain ⟨H₀, hg⟩ := eventually_atTop.mp eventually_gap
  have hp : 0 < δ/100*b := by positivity
  filter_upwards [hc δ hd, scaled_height_size hb, tendsto_log_atTop.eventually_gt_atTop 1,
    hz.eventually_ge_atTop 3, hz.eventually_ge_atTop A, ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop H₀, below_scale (isLittleO_low_scale (1/2)) hp,
    below_scale (isLittleO_loglog_scale (1/2)) hp] with x h hy hl hz₀ ha' hlo hgap hbase hstep
  intro L Z Y T ht' h₁ h₂
  have hL := zero_lt_one.trans hl
  have hZ : 0 < Z := log_pos hl
  have heq : Y = sharpHeight b x := by
    dsimp only [Y,L,Z]
    rw [show (3/2:ℝ) = 1+1/2 by norm_num]
    rfl
  rw [heq]
  let S := sharpHeight b x / Z^3
  have hs : 0 < S := div_pos (by linarith [hy.1]) (by positivity)
  have hs₀ : L^(1/3:ℝ)*Z ≤ δ/100*S := by
    unfold S Z
    rw [sharp_budget hl, ← mul_assoc]
    exact hbase
  have hs₁ : Z ≤ δ/100*S := by
    unfold S Z
    rw [sharp_budget hl, ← mul_assoc]
    exact hstep
  have hJ : Z/3 ≤ log (log T) := by
    have hle := log_le_log (rpow_pos_of_pos hL _) h₁
    rw [log_rpow hL] at hle
    unfold Z L
    linarith
  let H := log T
  let m₀ := ⌈H^(1/3:ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  have hH : 1 ≤ H := hlo.trans h₁
  obtain ⟨hm,hstart,hend⟩ := end_levels hH (show 0 < log H by
    unfold H
    linarith)
    (hg _ (hgap.trans h₁))
  obtain ⟨hmono,hfirst,hinc,hcount⟩ := sharp_levels n ha ha' hL rfl hz₀ hJ hH
    (by unfold L at h₂; linarith) (by linarith [hy.1] : 0 < sharpHeight b x) (by
      linarith only [hy.2,hz₀]) hm hstart hend
  have htend := sum_bins rh (n := n) (m₀ := m₀) (E := (ω+δ/2)*S) ht' hy.1 rfl rfl
    (h T ht' h₁ h₂) ⟨hmono, hfirst.trans (by
      linarith only [hs₀, mul_nonneg hw hs.le, mul_nonneg hd.le hs.le]), by
        intro j hj
        refine (hinc j hj).trans (add_le_add_right ?_ _)
        change 8*Z ≤ (ω+δ/2)*S - (ω+δ/4)*S
        linarith only [hs₁, mul_nonneg hd.le hs.le]⟩
  have hfinal : (ω+δ/2)*S + log ((n:ℝ)+1) ≤ (ω+δ)*S := by
    linarith only [hs₁,hcount,mul_nonneg hd.le hs.le]
  rcases le_or_gt ((∫ t in Icc T (2*T), exp (zetaLog (1/2+1/sharpHeight b x) t)) / T) 0 with h₀|h₀
  · have hn : 0 ≤ (∫ t in Icc T (2*T), exp (zetaLog (1/2+1/sharpHeight b x) t)) / T :=
      div_nonneg (integral_nonneg (fun _ => (exp_pos _).le)) ht'.le
    rw [le_antisymm h₀ hn, log_zero]
    exact mul_nonneg (by positivity) hs.le
  · exact (log_le_iff_le_exp h₀).mpr (htend.trans (exp_le_exp.mpr hfinal))

end ShellAnalysis.V08
