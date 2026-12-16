import ShellAnalysis.MajorantData

/-! Uniform scalar estimates for the two cutoffs of §4.1. -/
noncomputable section
namespace ShellAnalysis
open Filter Real Set

/-- The constants C and K are those of Lemma 2.1 and the bound for the
prime harmonic sum. A single explicit error allowance works for both
cutoffs and for every level in the block. -/
structure MajorantSize (C K H : ℝ) : Prop where
  large : 1 ≤ H
  jlarge : 20 ≤ log H
  ratio : 4*log H ≤ H
  ratio2 : 10*log (log H) ≤ log H
  cutoff : 3/2*log H ≤ H^(2/3 : ℝ)
  error : (30*C*K+C) * log H ^ 2 ≤ H^(1/4 : ℝ) / 20

private theorem log_small (c : ℝ) :
    ∀ᶠ H : ℝ in atTop, c * log H ≤ H := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 1 by norm_num)).const_mul_left c
  filter_upwards [h.eventuallyLE, eventually_gt_atTop (0:ℝ)] with H he hp
  simp only [Real.rpow_one, Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at he
  exact (le_abs_self _).trans he

theorem eventually_majorant_size (C K : ℝ) :
    ∀ᶠ H : ℝ in atTop, MajorantSize C K H := by
  have h := (isLittleO_log_rpow_atTop (show (0:ℝ) < 2/3 by norm_num)).const_mul_left (3/2)
  have h' := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/4 by norm_num)).const_mul_left
    (20*(30*C*K+C))
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 20,
    log_small 4, tendsto_log_atTop.eventually (log_small 10), h.eventuallyLE, h'.eventuallyLE]
    with H hh hj hr hr' hc he
  have hp := zero_lt_one.trans_le hh
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp _).le] at hc he
  refine ⟨hh, hj, hr, hr', (le_abs_self _).trans hc, ?_⟩
  have hle := (le_abs_self _).trans he
  rw [Real.rpow_two] at hle
  linarith

/-- The loss of one unit in the deterministic term is uniform for all
positive v, including v ≥ 1. -/
theorem log_exp_loss {v : ℝ} (hv : 0 < v) :
    0 ≤ log (1/(1-exp (-v))) ∧
    log (1/(1-exp (-v))) ≤ 1 + max (log (1/v)) 0 := by
  have hd : 0 < 1 - exp (-v) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h₀ := Real.exp_pos (-v)
  refine ⟨Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith)), ?_⟩
  have h₁ : 1/(1-exp (-v)) ≤ 1 + 1/v := by
    have he := Real.add_one_le_exp v
    rw [div_le_iff₀ hd, Real.exp_neg]
    have hp := Real.exp_pos v
    field_simp
    linarith
  have h₂ : 1 + 1/v ≤ 2 * max (1/v) 1 := by
    linarith [le_max_left (1/v) 1, le_max_right (1/v) 1]
  refine (Real.log_le_log (by positivity) (h₁.trans h₂)).trans ?_
  rw [Real.log_mul (by norm_num) (by positivity)]
  have hlog : log (max (1/v) 1) ≤ max (log (1/v)) 0 := by
    rcases le_total (1/v) 1 with h | h
    · rw [max_eq_right h, Real.log_one]
      exact le_max_right _ _
    · rw [max_eq_left h]
      exact le_max_left _ _
  exact add_le_add (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]) hlog

theorem MajorantSize.terminal {C K H : ℝ} (hs : MajorantSize C K H)
    {m : ℝ} (hm : 2*H/log H - 1 ≤ m) : 3/2*H ≤ m*log m := by
  have hj := hs.jlarge
  have hh := hs.large
  have hr := hs.ratio
  have hj' : 0 < log H := by linarith
  have h₁ : 4 ≤ H/log H := (le_div_iff₀ hj').mpr hr
  rw [mul_div_assoc] at hm
  have h₂ : H/log H ≤ m := by linarith
  have h₃ := Real.log_le_log (show 0 < H/log H by linarith) h₂
  rw [Real.log_div (by linarith) hj'.ne'] at h₃
  have h₄ : 9/10*log H ≤ log m := by linarith [hs.ratio2]
  have h₅ : 7/4*(H/log H) ≤ m := by linarith
  calc
    _ ≤ 7/4*(H/log H) * (9/10*log H) := by
      field_simp
      linarith
    _ ≤ _ := mul_le_mul h₅ h₄ (by positivity) (by linarith)

theorem MajorantSize.top_power {C K H : ℝ} (hs : MajorantSize C K H) :
    √(exp (3/2*log H)) * H^(1/4 : ℝ) = H := by
  have hp := zero_lt_one.trans_le hs.large
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,
    Real.rpow_def_of_pos hp, ← Real.exp_add]
  convert Real.exp_log hp using 2
  ring

/-- Uniform control of the scale carrying both the prime-power loss and
the additive error in the analytic majorant. -/
theorem MajorantSize.loss {C K H : ℝ} (hs : MajorantSize C K H) (hc : 0 < C) (hk : 0 < K) :
    3*C*log H * (4 * (K * (1+log H))) + C ≤ H^(1/4 : ℝ)/20 ∧
    3*C*log H * (K * (1+log H)) ≤ H^(1/4 : ℝ)/20 := by
  have hj := hs.jlarge
  have h₁ : 12 * log H * (1+log H) ≤ 30 * log H ^ 2 := by nlinarith
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_pos hc hk).le
  have h₃ := mul_le_mul_of_nonneg_left (show 1 ≤ log H ^ 2 by nlinarith) hc.le
  have h₄ : 0 ≤ 3*C*log H * (K * (1+log H)) := by
    have : 0 < log H := by linarith
    positivity
  constructor <;> linarith [hs.error]

end ShellAnalysis
