import ShellAnalysis.PrimeCoeffTerm08

/-! # Paper 1, §6. A uniform error for the prime coefficient series

The shifted and unshifted harmonic series have the same sum. The
geometric contribution has a factor 1-y, including at the endpoint. -/
namespace ShellAnalysis.V08
open Real

private theorem coeff_geom_series {v : ℝ} (hv : 0 < v) :
    HasSum (fun j : ℕ => (1-exp (-v))*exp (-v*j)) 1 := by
  have h := exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have hs := (hasSum_geometric_of_lt_one (exp_pos (-v)).le h).mul_left (1-exp (-v))
  rw [mul_inv_cancel₀ (sub_pos.mpr h).ne'] at hs
  simpa only [Real.exp_mul_natCast] using hs

theorem prime_coeff_series :
    ∃ C : ℝ, 0 < C ∧ ∀ v y : ℝ, 0 < v → v ≤ 1/2 → 1/2 ≤ y → y ≤ 1 →
      |(∑' j : ℕ, coeffTerm v y j) - 2*y*(1-y)*log (1/v)| ≤ C*(1-y) := by
  refine ⟨10,by norm_num,?_⟩
  intro v y hv hv' hy hy'
  have hy₀ : 0 < y := by linarith only [hy]
  have hy₁ := sub_nonneg.mpr hy'
  have hp : 0 ≤ 2*y*(1-y) := by positivity
  have hj : HasSum (fun j : ℕ => if j = 0 then (2:ℝ) else 0) 2 := by
    simpa only [eq_comm] using hasSum_ite_eq (0:ℕ) (2:ℝ)
  have hs := hasSum_scalar_series hv
  have hshift := hs
  rw [← hasSum_nat_add_iff' 1] at hshift
  simp only [Finset.sum_range_one,Nat.cast_zero,div_zero,sub_zero,Nat.cast_add,
    Nat.cast_one] at hshift
  have hl := hshift.mul_left (2*y*(1-y))
  have hu := ((hj.add hs).mul_left (2*y*(1-y))).add
    ((coeff_geom_series hv).mul_left (4*(1-y)))
  have hsum := (coefficient_sum hv hy₀ hy').1
  have hlo := hl.summable.tsum_le_tsum
    (fun j => (prime_coeff_term hv hv' hy hy' j).1) hsum
  have hhi := hsum.tsum_le_tsum (fun j => (prime_coeff_term hv hv' hy hy' j).2) hu.summable
  rw [hl.tsum_eq] at hlo
  rw [hu.tsum_eq] at hhi
  have hpos : 0 < 1-exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  have hlog : log (1/v) ≤ log (1/(1-exp (-v))) :=
    log_le_log (by positivity) (one_div_le_one_div_of_le hpos
      (by linarith only [add_one_le_exp (-v)]))
  have hlog' := (log_exp_loss hv).2
  rw [max_eq_left (log_nonneg ((le_div_iff₀ hv).mpr (by linarith only [hv'])))] at hlog'
  rw [abs_le]
  constructor
  · linarith only [hlo,mul_le_mul_of_nonneg_left hlog hp,hy₁]
  · linarith only [hhi,mul_le_mul_of_nonneg_left hlog' hp,mul_le_mul_of_nonneg_right hy' hy₁]

end ShellAnalysis.V08
