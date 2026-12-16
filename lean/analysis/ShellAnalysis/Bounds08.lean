import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Linarith

/-!
# Certified decimal intervals for the constants in v0.8

The interval endpoints below are exact rationals. Mathlib's Taylor
remainder estimate is applied at 5/128 and 1/4. Multiplication by the
bounds on exp(1) gives both required exponents. No floating-point
evaluation is used in the proofs.
-/

namespace ShellAnalysis.V08
open Real

private theorem e_interval : 2.718281828459 < exp 1 ∧ exp 1 < 2.718281828460 := by
  obtain ⟨hu, hl⟩ := abs_sub_le_iff.mp exp_one_near_20
  constructor <;> linarith only [hl, hu]

private theorem small_exp_interval :
    1.039835471336 < exp (5/128) ∧ exp (5/128) < 1.039835471337 := by
  have h := Real.exp_bound (x := 5/128) (n := 7) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨hu, hl⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]

theorem mix_exp_interval :
    7.68340263134 < exp (261/128) ∧ exp (261/128) < 7.68340263138 := by
  rw [show (261/128 : ℝ) = 1 + 1 + 5/128 by norm_num, exp_add, exp_add]
  obtain ⟨el, eu⟩ := e_interval
  obtain ⟨sl, su⟩ := small_exp_interval
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left sl (by positivity))
    refine lt_trans ?_ (mul_lt_mul_of_pos_right (mul_self_lt_mul_self (by norm_num) el)
      (by norm_num))
    norm_num
  · refine lt_trans (mul_lt_mul_of_pos_left su (by positivity)) ?_
    refine lt_trans (mul_lt_mul_of_pos_right (mul_self_lt_mul_self (exp_pos 1).le eu)
      (by norm_num)) ?_
    norm_num

/-- Theorem 1, coefficient in the leading exponential term. -/
theorem main_constant_bounds :
    3.72945314 < √(8 * 407 * 107 / (2916 * 66) * exp (261/128)) ∧
      √(8 * 407 * 107 / (2916 * 66) * exp (261/128)) < 3.72945315 := by
  obtain ⟨lo, hi⟩ := mix_exp_interval
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith only [lo]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hi])⟩

/-- The same profile with the large sieve alone on the compact range. -/
theorem mix_sieve_bounds :
    4.142287441 < √(16 * 407 / 2916 * exp (261/128)) ∧
      √(16 * 407 / 2916 * exp (261/128)) < 4.142287442 := by
  obtain ⟨lo, hi⟩ := mix_exp_interval
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith only [lo]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hi])⟩

private theorem quarter_exp_interval :
    1.28402541668 < exp (1/4) ∧ exp (1/4) < 1.28402541669 := by
  have h := Real.exp_bound (x := 1/4) (n := 10) (by norm_num) (by norm_num)
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  obtain ⟨hu, hl⟩ := abs_le.mp h
  constructor <;> linarith only [hl, hu]

theorem slope_exp_interval :
    3.4903429574 < exp (5/4) ∧ exp (5/4) < 3.4903429575 := by
  rw [show (5/4 : ℝ) = 1 + 1/4 by norm_num, exp_add]
  obtain ⟨el, eu⟩ := e_interval
  obtain ⟨sl, su⟩ := quarter_exp_interval
  constructor
  · refine lt_trans ?_ (mul_lt_mul_of_pos_left sl (exp_pos 1))
    refine lt_trans ?_ (mul_lt_mul_of_pos_right el (by norm_num))
    norm_num
  · refine lt_trans (mul_lt_mul_of_pos_left su (exp_pos 1)) ?_
    refine lt_trans (mul_lt_mul_of_pos_right eu (by norm_num)) ?_
    norm_num

/-- The v0.7 exponential profile at slope 4/9, retained in Remark 1.1. -/
theorem slope_constant_bounds :
    3.773703672 < √(8 * 3395584 * 107 / (10793861 * 66) * exp (5/4)) ∧
      √(8 * 3395584 * 107 / (10793861 * 66) * exp (5/4)) < 3.773703673 := by
  obtain ⟨lo, hi⟩ := slope_exp_interval
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith only [lo]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hi])⟩

theorem slope_sieve_bounds :
    4.191436309 < √(16 * 3395584 / 10793861 * exp (5/4)) ∧
      √(16 * 3395584 / 10793861 * exp (5/4)) < 4.191436310 := by
  obtain ⟨lo, hi⟩ := slope_exp_interval
  exact ⟨Real.lt_sqrt_of_sq_lt (by linarith only [lo]),
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith only [hi])⟩

end ShellAnalysis.V08
