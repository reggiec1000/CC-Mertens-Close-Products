import ShellAnalysis.SharpShift08
import ShellAnalysis.Coefficient08

/-! # Paper 1, §8.1(ii). First-moment input for the sharp transfer

The little-o term is written with an arbitrary positive tolerance.
The threshold for x can depend on b, ω and the tolerance, but works
simultaneously for every height in the stated range. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

def FirstMomentAt (b ω : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ x : ℝ in atTop,
    let L := log x
    let Z := log L
    let Y := b * (√L * Z^(3/2:ℝ))
    ∀ T : ℝ, 0 < T → L^(1/3:ℝ) ≤ log T → log T ≤ 2*L + 1 →
      log ((∫ t in Icc T (2*T), exp (zetaLog (1/2 + 1/Y) t)) / T) ≤
        (ω + δ) * (Y / Z^3)

/-- Only this part of §8.1(ii) is needed with the profile of §8.3.
The parameter η stays strictly below 66/107. -/
def SharpFirstMoment : Prop :=
  ∀ b η : ℝ, 0 < b → b ≤ 1 → 0 < η → η < 66/107 →
    FirstMomentAt b (2 * gammaVariance * exp (gammaCost - 1) / η)

theorem sharp_blocks (rh : RiemannHypothesis) {b ω δ : ℝ}
    (hb : 0 < b) (hb' : b ≤ 1) (hd : 0 < δ) (hm : FirstMomentAt b ω) :
    ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2),
      (∫ t in Icc T (2*T), invZeta (sharpShift b x) t) / T ≤
        exp (((ω+δ)*b) * scale (1/2) x) := by
  filter_upwards [hm δ hd,sharp_height_range hb hb',tendsto_log_atTop.eventually_gt_atTop 1]
    with x hx hy hl
  intro T hT
  have ht : 0 < T := (exp_pos _).trans_le hT.1
  have h₁ : log x ^ (1/3:ℝ) ≤ log T := (le_log_iff_exp_le ht).mpr hT.1
  have h₂ : log T ≤ 2*log x + 1 := by
    have h := log_le_log ht hT.2
    rw [log_pow,Nat.cast_ofNat] at h
    linarith only [h]
  have hlog := hx T ht h₁ h₂
  rw [show (3/2:ℝ) = 1+1/2 by norm_num] at hlog
  change log ((∫ t in Icc T (2*T), exp (zetaLog (sharpShift b x) t)) / T) ≤
    (ω+δ) * (sharpHeight b x / (log (log x))^3) at hlog
  obtain ⟨hs,hs'⟩ := sharp_shift_bounds hy.1
  have he (t : ℝ) : exp (zetaLog (sharpShift b x) t) = invZeta (sharpShift b x) t := by
    rw [zetaLog,exp_neg,exp_log (norm_pos_iff.mpr (zeta_vertical_ne_zero rh hs hs'.ne t)),
      invZeta]
  simp_rw [he,sharp_budget hl,← mul_assoc] at hlog
  rcases le_or_gt ((∫ t in Icc T (2*T), invZeta (sharpShift b x) t) / T) 0 with h|h
  · exact h.trans (exp_pos _).le
  · exact (log_le_iff_le_exp h).mp hlog

end ShellAnalysis.V08
