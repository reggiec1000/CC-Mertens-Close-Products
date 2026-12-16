import ShellAnalysis.MajorantSize
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-! The positive-index logarithmic series in the prime-power coefficient
estimate. The index zero contributes zero by Lean's division convention. -/

namespace ShellAnalysis
open Real

theorem hasSum_scalar_series {v : ℝ} (hv : 0 < v) :
    HasSum (fun j : ℕ => exp (-v*j) / (j:ℝ)) (log (1/(1-exp (-v)))) := by
  have h : |exp (-v)| < 1 := by
    rw [abs_of_pos (exp_pos _), exp_lt_one_iff]
    exact neg_neg_of_pos hv
  simp_rw [Real.exp_mul_natCast]
  rw [← hasSum_nat_add_iff' 1]
  simpa only [Finset.sum_range_one, Nat.cast_zero, div_zero, sub_zero, Nat.cast_add,
    Nat.cast_one, one_div, Real.log_inv] using Real.hasSum_pow_div_log_of_abs_lt_one h

theorem scalar_series {v : ℝ} (hv : 0 < v) :
    Summable (fun j : ℕ => exp (-v*j) / (j:ℝ)) ∧
      (∑' j : ℕ, exp (-v*j) / (j:ℝ)) ≤ 1 + max (log (1/v)) 0 := by
  have h := hasSum_scalar_series hv
  exact ⟨h.summable, h.tsum_eq.trans_le (log_exp_loss hv).2⟩

end ShellAnalysis
