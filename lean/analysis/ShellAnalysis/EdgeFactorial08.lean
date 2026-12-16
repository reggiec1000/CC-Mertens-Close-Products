import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic

/-! # The factorial term in the sharp edge bound

The tangent inequality for the logarithm gives the required one-sided
factorial estimate including the linear term. Zero order is allowed, so
an empty band does not require taking the logarithm of its coefficient. -/

noncomputable section
namespace ShellAnalysis.V08
open Real

private theorem log_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    y * (log x - log y) ≤ x - y := by
  rw [← log_div hx.ne' hy.ne']
  refine (mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hx hy)) hy.le).trans_eq ?_
  rw [mul_sub, show y * (x/y) = x by field_simp, mul_one]

private theorem factorial_upper (n : ℕ) :
    log (n.factorial:ℝ) ≤ ((n:ℝ)+1)*log ((n:ℝ)+1) - n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hn : 0 < (n:ℝ)+1 := by positivity
    have hf : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
    have h := log_tangent hn (show 0 < (n:ℝ)+1+1 by positivity)
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, log_mul hn.ne' hf.ne']
    linarith only [ih,h]

theorem factorial_tangent {m a U D w Q R c : ℝ} (r : ℕ) (hm : 0 < m)
    (hU : 0 < U) (hD : 0 < D) (hQ : 0 < Q) (hR : 0 < R) (hc : 0 ≤ c)
    (ha : a = exp w * c^2 / (D*Q)) (hr : (r:ℝ) ≤ a*m*R) (hr' : (r:ℝ) ≤ 2*m) :
    (r.factorial:ℝ) * (D/U)^r ≤ (c*m)^(2*r) *
      exp (1 + log (2*m+1) - (r:ℝ)*(log m + log U + 1 + log Q - log R - w)) := by
  by_cases hzero : r = 0
  · subst r
    simp only [Nat.factorial_zero, Nat.cast_one, pow_zero, Nat.cast_zero, zero_mul, mul_zero,
      sub_zero, one_mul, one_le_exp_iff]
    exact add_nonneg zero_le_one (log_nonneg (by linarith only [hm]))
  have hr₀ : 0 < (r:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hzero
  have hc₀ : 0 < c := by
    refine lt_of_le_of_ne hc ?_
    intro he
    rw [ha, ← he] at hr
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      zero_div, zero_mul] at hr
    exact hr₀.not_ge hr
  have hf : 0 < (r.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hlog := log_le_log hr₀ hr
  rw [ha, log_mul (by positivity) hR.ne', log_mul (by positivity) hm.ne',
    log_div (by positivity) (by positivity), log_mul (exp_pos w).ne' (by positivity),
    log_exp, log_pow, Nat.cast_ofNat, log_mul hD.ne' hQ.ne'] at hlog
  have hstep := log_tangent (show 0 < (r:ℝ)+1 by positivity) hr₀
  have hsize := log_le_log (show 0 < (r:ℝ)+1 by positivity) (add_le_add_left hr' 1)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul hf.ne' (by positivity), log_pow, log_div hD.ne' hU.ne',
    log_mul (by positivity) (exp_pos _).ne', log_exp, log_pow, Nat.cast_mul, Nat.cast_ofNat,
    log_mul hc₀.ne' hm.ne']
  linarith only [factorial_upper r, hstep, hsize, mul_le_mul_of_nonneg_left hlog hr₀.le]

end ShellAnalysis.V08
