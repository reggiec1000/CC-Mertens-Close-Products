import ShellAnalysis.ShiftScale08

/-! # Paper 1, §6.1. Uniform error accounting

We split the desired estimate in half. The weight above a conductor
and the primitive sieve suffice for the first half. Any fixed power
saving in T for the discrepancy suffices for the second. -/
namespace ShellAnalysis.V08
open Real

variable {H J a m C θ σ u δ : ℝ} {k : ℕ}

private theorem shift_count_log (s : ShiftScale H J a m) :
    log (2*H+2) ≤ 2*J := by
  have hj : 4 ≤ J := by linarith only [s.large]
  have hH : 1 ≤ H := s.height ▸ one_le_exp_iff.mpr (by linarith only [hj])
  have hh := zero_lt_one.trans_le hH
  have h₁ : 4 ≤ exp J := by linarith only [add_one_le_exp J,hj]
  rw [log_le_iff_le_exp (by positivity),two_mul J,exp_add,s.height]
  rw [s.height] at h₁
  linarith only [hH,mul_le_mul_of_nonneg_right h₁ hh.le]

private theorem shift_unit_cost (s : ShiftScale H J a m) :
    0 < J ∧ 1 ≤ log J ∧ J ≤ m ∧ m ≤ m*log J := by
  have hj : 0 < J := by linarith only [s.large]
  have hlog : 1 ≤ log J := (le_log_iff_exp_le hj).mpr
    (by linarith only [s.large,exp_one_lt_three])
  have hm : J ≤ m := by linarith only [s.room,s.lower,s.upper,hj]
  exact ⟨hj,hlog,hm,le_mul_of_one_le_right (hj.le.trans hm) hlog⟩

theorem shift_small_budget (s : ShiftScale H J a m)
    (hC : 0 < C) (hC' : 2*C+2 ≤ J) (ht : θ ≤ 1) (hk : (k:ℝ) ≤ 2*m)
    (hgap : 100*log J ≤ (θ-σ)*J) :
    (2*H+2) * (exp (a - shiftKappa a J*(θ*H) + 10*exp (shiftKappa a J*a)*5) *
      exp a * ((200:ℝ)^k * (2*C+2))) ≤ (1/J)^k * exp (-(σ*m*J)) / 2 := by
  obtain ⟨hj,hlog,hjm,hml⟩ := shift_unit_cost s
  have hh := (exp_pos J).trans_eq s.height
  have hm := hj.trans_le hjm
  have ha : 0 < a := by linarith only [s.room,hj]
  have hlog₀ : 0 ≤ log J := by linarith only [hlog]
  have hκ : shiftKappa a J * (θ*H) = θ*m*(J-3*log J) := by
    rw [← s.length,shiftKappa]
    field_simp
  have hc := log_le_log (by positivity) hC'
  have hc₁ : log J ≤ J := by linarith only [log_le_sub_one_of_pos hj]
  have h200 := log_le_log (by norm_num : (0:ℝ) < 200)
    (show 200 ≤ J by linarith only [s.large])
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ J by linarith only [s.large])
  rw [← log_le_log_iff (by positivity) (by positivity)]
  rw [log_mul (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_mul (exp_pos _).ne' (exp_pos _).ne',log_exp,log_exp,
    log_mul (by positivity) (by positivity),log_pow, log_div (by positivity) (by norm_num),
    log_mul (by positivity) (exp_pos _).ne',log_pow,log_div one_ne_zero hj.ne',
    log_exp,log_one,hκ]
  linarith only [s.upper,s.lower,hjm,hml,hm,shift_count_log s,hc,hc₁,h2,
    mul_le_mul_of_nonneg_left h200 (Nat.cast_nonneg k),
    mul_le_mul_of_nonneg_right hk hlog₀, mul_le_mul_of_nonneg_right ht (mul_nonneg hm.le hlog₀),
    mul_le_mul_of_nonneg_left hgap hm.le]

theorem shift_error_budget (s : ShiftScale H J a m) (hs : σ ≤ 1)
    (hk : (k:ℝ) ≤ 2*m) (hξ : m*J^2/H ≤ u) (hd : 4*u ≤ δ*J) :
    exp (-(δ*H)) ≤ (1/J)^k * exp (-(σ*m*J)) / 2 := by
  obtain ⟨hj,hlog,hjm,_⟩ := shift_unit_cost s
  have hh := (exp_pos J).trans_eq s.height
  have hm := hj.trans_le hjm
  have hm₁ : 1 ≤ m := by linarith only [s.large,hjm]
  have hsmall : 4*m*J ≤ δ*H := by
    apply le_of_mul_le_mul_right _ hj
    linarith only [(div_le_iff₀ hh).mp hξ,mul_le_mul_of_nonneg_right hd hh.le]
  have h2 := log_le_log (by norm_num : (0:ℝ) < 2)
    (show 2 ≤ J by linarith only [s.large])
  have hc₁ : log J ≤ J := by linarith only [log_le_sub_one_of_pos hj]
  rw [← log_le_log_iff (by positivity) (by positivity),log_exp,
    log_div (by positivity) (by norm_num),log_mul (by positivity) (exp_pos _).ne',
    log_pow,log_div one_ne_zero hj.ne',log_one,log_exp]
  linarith only [hsmall,h2,hc₁,le_mul_of_one_le_left hj.le hm₁,
    mul_le_mul_of_nonneg_right hs (mul_nonneg hm.le hj.le),
    mul_le_mul_of_nonneg_left hc₁ (Nat.cast_nonneg k),mul_le_mul_of_nonneg_right hk hj.le]

end ShellAnalysis.V08
