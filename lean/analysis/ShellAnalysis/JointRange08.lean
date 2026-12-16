import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.2. Lengths after cancellation

The admissible common factor removes at most 2u m/log H primes.
The remaining product therefore stays in the residue estimate's
window and is large enough to cross the divisor threshold.
-/

namespace ShellAnalysis.V08
open Real Filter Finset

theorem joint_reduced_range {K u η C θ : ℝ} (hK : 0 < K) (hu : 0 < u)
    (he : 0 < η) (he' : η < 66/107) (hc : 0 < C) (ht : θ < 66/107) :
    ∀ᶠ H : ℝ in atTop, ∀ (m : ℝ) (r : ℕ), H^(1/3:ℝ) ≤ m → m*(log H)^2/H ≤ u →
      |(r:ℝ)-m| ≤ C*m/log H →
      ∀ c ∈ cancelLengths r ((H/m)*(1-K/log m)) (η*m*log H),
        |((r-c:ℕ):ℝ)-m| ≤ (C+2*u)*m/log H ∧
        θ*H ≤ ((r-c:ℕ):ℝ)*((H/m)*(1-K/log m)) := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop (30*K),
    tendsto_log_atTop.eventually_ge_atTop (10*(C+2*u))] with H hH hk hj
  intro m r hm₀ hu₀ hr c hcan
  have hJ : 0 < log H := lt_of_lt_of_le (by positivity) hj
  have hm := (rpow_pos_of_pos hH _).trans_le hm₀
  have hlog := log_le_log (rpow_pos_of_pos hH _) hm₀
  rw [log_rpow hH] at hlog
  have hm' : 0 < log m := by linarith only [hk,hlog,hK]
  have hbase : 9/10 ≤ 1-K/log m := by
    rw [le_sub_comm, div_le_iff₀ hm']
    linarith only [hk,hlog]
  have hL := mul_le_mul_of_nonneg_left hbase (div_pos hH hm).le
  obtain ⟨hcr,hgap⟩ := mem_filter.mp hcan
  have h₁ : (c:ℝ) * (H/m) ≤ 2*m*log H := by
    have hη := mul_le_mul (le_refl (m*log H)) (show η ≤ 1 by linarith only [he'])
      he.le (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg c),hgap,hη,
      mul_pos hm hJ]
  have h₂ := mul_le_mul_of_nonneg_right h₁ hm.le
  rw [mul_assoc (c:ℝ),div_mul_cancel₀ _ hm.ne'] at h₂
  have hcount : (c:ℝ) ≤ 2*u*m/log H := by
    apply (le_div_iff₀ hJ).mpr
    apply le_of_mul_le_mul_right _ hH
    linarith only [mul_le_mul_of_nonneg_right h₂ hJ.le,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hH).mp hu₀) hm.le]
  have hclose : |((r-c:ℕ):ℝ)-m| ≤ (C+2*u)*m/log H := by
    rw [Nat.cast_sub (Nat.le_of_lt_succ (mem_range.mp hcr)),add_mul,add_div]
    obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
    exact abs_le.mpr ⟨by linarith only [hr₁,hcount],
      by linarith only [hr₂,hcount,Nat.cast_nonneg (α := ℝ) c]⟩
  have hsmall : (C+2*u)*m/log H ≤ m/10 :=
    (div_le_iff₀ hJ).mpr (by linarith only [mul_le_mul_of_nonneg_right hj hm.le])
  have hleft : 9/10*m ≤ ((r-c:ℕ):ℝ) := by
    linarith only [(abs_le.mp hclose).1,hsmall]
  refine ⟨hclose,?_⟩
  calc
    θ*H ≤ 81/100*H := mul_le_mul_of_nonneg_right (by linarith only [ht]) hH.le
    _ = (9/10*m)*((H/m)*(9/10)) := by field_simp; ring
    _ ≤ _ := mul_le_mul hleft hL (by positivity) (Nat.cast_nonneg _)

end ShellAnalysis.V08
