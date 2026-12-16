import ShellAnalysis.ShortGrid08

/-! # Paper 1, §6. Thresholds and the required decay

The threshold sum telescopes against the consecutive reciprocals. The
rate bound is uniform in the level m, since log H ≤ 3 log m. -/
noncomputable section
namespace ShellAnalysis.V08.PrimeWindow
open Real Filter Set

def rateConstant (u η : ℝ) :=
  log 3 + 2 + log (4/gammaVariance) + η*u

namespace ShortScale
variable {l u ρ K : ℝ} {i : PrimeWindow l u} (h : i.ShortScale K)
include h

theorem positive (hr : 0 < ρ) (k : ℕ) : 0 < i.threshold K ρ k := by
  have hk := zero_lt_one.trans_le h.start
  have hm := h.pos
  unfold threshold
  positivity

theorem thresholds (hr : 0 < ρ) (n : ℕ) :
    (∑ k ∈ Finset.range n, i.threshold K ρ k) ≤ ρ*i.m/2 := by
  let D := ρ*i.m/4
  have hD : 0 < D := by unfold D; exact div_pos (mul_pos hr h.pos) (by norm_num)
  have hk := zero_lt_one.trans_le h.start
  have hsum (j : ℕ) :
      (∑ k ∈ Finset.range j, i.threshold K ρ k) + D/(K+j) ≤ D := by
    induction j with
    | zero =>
      simp only [Finset.range_zero,Finset.sum_empty,zero_add,Nat.cast_zero,add_zero]
      exact div_le_self hD.le h.start
    | succ j ih =>
      have hx : 0 < K+j := by positivity
      have hd : i.threshold K ρ j ≤ D/(K+j) - D/(K+j+1) := by
        calc
          _ = D/(K+j+1)^2 := by unfold threshold D; field_simp
          _ ≤ D/((K+j)*(K+j+1)) := by
            apply div_le_div_of_nonneg_left hD.le (by positivity)
            rw [sq]
            exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
          _ = _ := by field_simp; ring
      rw [Finset.sum_range_succ,Nat.cast_succ,← add_assoc K]
      linarith only [hd,ih]
  have hD' : D ≤ ρ*i.m/2 := by unfold D at hD ⊢; linarith only [hD]
  exact (le_add_of_nonneg_right (by positivity : 0 ≤ D/(K+n))).trans ((hsum n).trans hD')

theorem rate {η : ℝ} (he : 0 < η) :
    edgeRate gammaVariance η 0 i.H i.m + i.m ≤
      i.m*(i.U + log i.U + rateConstant u η) := by
  have hh := zero_lt_one.trans h.height
  have hlog := log_le_log (rpow_pos_of_pos hh _) i.lower
  rw [log_rpow hh] at hlog
  have hu : 0 < i.U := by linarith only [h.ten]
  have hJ : log i.H ≤ 3*i.U := by unfold U; linarith only [hlog]
  have hv := log_le_log (log_pos h.height) hJ
  rw [log_mul (by norm_num : (3:ℝ) ≠ 0) hu.ne'] at hv
  unfold edgeRate rateConstant
  change i.m * (i.U + log (log i.H) + 1 + log (4/gammaVariance) +
    η*(i.m*(log i.H)^2/i.H) - 0) + i.m ≤ _
  linarith only [mul_le_mul_of_nonneg_left hv h.pos.le,
    mul_le_mul_of_nonneg_left i.level.2 (mul_pos h.pos he).le]

end ShortScale
end ShellAnalysis.V08.PrimeWindow
