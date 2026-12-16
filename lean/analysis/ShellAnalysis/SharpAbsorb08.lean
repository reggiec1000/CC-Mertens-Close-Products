import ShellAnalysis.Vertical

/-! # Paper 1, §8.2. Subleading terms in the contour estimate

The number of blocks, the length of the low interval and a fixed
truncation error together cost at most ε times the exponential scale
for any fixed ε > 0 and all sufficiently large real endpoints. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Asymptotics

theorem below_scale {f : ℝ → ℝ} (h : f =o[atTop] scale (1/2)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, f x ≤ ε * scale (1/2) x := by
  filter_upwards [eventually_le_scale (h.const_mul_left ε⁻¹)] with x hx
  exact (inv_mul_le_iff₀ he).mp hx

theorem low_interval_range :
    ∀ᶠ x : ℝ in atTop, 1 ≤ lowHeight x ∧ lowHeight x ≤ x^2 := by
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_gt_atTop (1:ℝ)] with x hl hx
  have hx' := zero_lt_one.trans hx
  have hh : log x ^ (1/3:ℝ) ≤ log x := by
    simpa only [rpow_one] using
      rpow_le_rpow_of_exponent_le hl (by norm_num : (1/3:ℝ) ≤ 1)
  have hp := zero_lt_one.trans_le hl
  refine ⟨one_le_exp_iff.mpr (by positivity),?_⟩
  exact ((exp_le_exp.mpr hh).trans_eq (exp_log hx')).trans (by nlinarith)

private theorem absorb_bound {x S A C δ : ℝ} (hx : 1 ≤ x) (hs : 0 < S) (ha : 0 ≤ A)
    (hd : 0 < δ) (hl : log x ≤ exp (δ*S)) (ht : lowHeight x ≤ exp (δ*S))
    (hc : |C| + (3 + 2/log 2) ≤ exp (δ*S)) :
    C + (2*lowHeight x + (1 + 2*log x / log 2)) * (√x * exp (A*S)) ≤
      √x * exp ((A+2*δ)*S) := by
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ : 1 ≤ exp (δ*S) := one_le_exp_iff.mpr (by positivity)
  have hroot : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have h₀ : 1 ≤ √x * exp (A*S) :=
    one_le_mul_of_one_le_of_one_le hroot (one_le_exp_iff.mpr (by positivity))
  have hc₀ : C ≤ (|C| * exp (δ*S)) * (√x * exp (A*S)) :=
    (le_abs_self _).trans ((le_mul_of_one_le_right (abs_nonneg _) h₁).trans
      (le_mul_of_one_le_right (by positivity) h₀))
  have hcost : 2*lowHeight x + (1 + 2*log x / log 2) ≤ (3 + 2/log 2) * exp (δ*S) := by
    rw [add_mul,div_mul_eq_mul_div]
    linarith only [ht,h₁,div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hl (by norm_num : (0:ℝ) ≤ 2)) h₂.le]
  refine (add_le_add hc₀ (mul_le_mul_of_nonneg_right hcost (by positivity))).trans ?_
  rw [← add_mul,← add_mul]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc
    (exp_pos _).le) (by positivity)).trans_eq ?_
  rw [show (A+2*δ)*S = A*S + (δ*S+δ*S) by ring,exp_add,exp_add]
  ring

theorem sharp_absorb (C : ℝ) {A ε : ℝ} (ha : 0 ≤ A) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      C + (2*lowHeight x + (1 + 2*log x / log 2)) * (√x * exp (A*scale (1/2) x)) ≤
        √x * exp ((A+ε)*scale (1/2) x) := by
  let δ := ε/2
  have hd : 0 < δ := half_pos he
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  let K := |C| + (3 + 2/log 2)
  have hk : 0 < K := by unfold K; positivity
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_scale_pos (1/2),below_scale (isLittleO_loglog_scale (1/2)) hd,
    below_scale (isLittleO_logpow_scale (1/2) 0 (a := 1/3) (by norm_num)) hd,
    (tendsto_scale_atTop (1/2)).eventually_ge_atTop (log K / δ)]
    with x hx hl hs hz ht hc
  have hp := zero_lt_one.trans hl
  simp only [rpow_zero,mul_one] at ht
  rw [show ε = 2*δ by unfold δ; ring]
  exact absorb_bound hx hs ha hd ((log_le_iff_le_exp hp).mp hz) (exp_le_exp.mpr ht)
    ((log_le_iff_le_exp hk).mp (by rw [mul_comm]; exact (div_le_iff₀ hd).mp hc))

end ShellAnalysis.V08
