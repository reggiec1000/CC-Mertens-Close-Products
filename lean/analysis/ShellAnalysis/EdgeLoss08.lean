import ShellAnalysis.SharpTail08

/-! # Paper 1, §6.3. Uniform absorption of finite mesh losses -/
namespace ShellAnalysis.V08
open Real Filter

/-- Once the numbers of pieces and mesh points are fixed, the logarithmic
losses fit inside the error allowance simultaneously at every level. -/
theorem edge_loss (n N : ℕ) {ρ : ℝ} (hp : 0 < ρ) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m ≤ 2*H/log H →
      (n:ℝ)*log H ≤ m ∧ (n:ℝ)*(1+log (2*m+1)) + n*(2*log H) ≤ ρ*m ∧
      (N:ℝ)+1 ≤ exp (ρ*m) := by
  have hsmall (c : ℝ) : ∀ᶠ H : ℝ in atTop, c*log H ≤ H^(1/3:ℝ) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).const_mul_left c
    filter_upwards [h.eventuallyLE, eventually_gt_atTop (0:ℝ)] with H hle hH
    rw [Real.norm_eq_abs, Real.norm_of_nonneg (rpow_pos_of_pos hH _).le] at hle
    exact (le_abs_self _).trans hle
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 5,
    hsmall n, hsmall (4*n/ρ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).eventually_ge_atTop (N/ρ)]
    with H hH hJ hn hρ hN
  intro m hl hu
  have hH₀ := zero_lt_one.trans_le hH
  have hm := (rpow_pos_of_pos hH₀ _).trans_le hl
  refine ⟨hn.trans hl,?_,?_⟩
  · have hlim := hu.trans (div_le_self (by positivity) (by linarith only [hJ]))
    have hlog := log_le_log (by positivity : 0 < 2*m+1)
      (by linarith only [hlim,hH] : 2*m+1 ≤ 5*H)
    rw [log_mul (by norm_num) hH₀.ne'] at hlog
    have hstep : 1+log (2*m+1) ≤ 2*log H := by
      linarith only [hlog,hJ,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
    rw [div_mul_eq_mul_div] at hρ
    linarith only [mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg n),
      (div_le_iff₀ hp).mp (hρ.trans hl)]
  · have he := (div_le_iff₀ hp).mp (hN.trans hl)
    linarith only [he,add_one_le_exp (ρ*m)]

end ShellAnalysis.V08
