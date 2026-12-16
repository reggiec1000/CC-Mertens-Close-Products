import ShellAnalysis.Paper2Euler

/-! # Paper 2, Lemma 2.4. Euler bound for all exponents away from zero

For d ≤ s ≤ 1, each prime contributes at most a constant depending
on d times P^(1-s)/p to the log of the Euler product. Summing over
all integers from 2 to P costs at most log P. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset ShellAnalysis.CloseProducts

private theorem wide_harmonic {P : ℝ} (hp : 1 < P) :
    (∑ p ∈ Nat.primesLE ⌊P⌋₊, 1/(p:ℝ)) ≤ log P := by
  let n := ⌊P⌋₊
  let f (i : ℕ) := log ((i:ℝ)-1)
  have hp₀ := zero_lt_one.trans hp
  have hn : 1 ≤ n := (Nat.le_floor_iff hp₀.le).mpr (by simpa using hp.le)
  have hsub : Nat.primesLE n ⊆ Ico 2 (n+1) := by
    intro p h
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
    exact mem_Ico.mpr ⟨hpr.two_le,Nat.lt_succ_of_le hle⟩
  calc
    _ ≤ ∑ i ∈ Ico 2 (n+1), 1/(i:ℝ) :=
      sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ ∑ i ∈ Ico 2 (n+1), (f (i+1)-f i) := by
      apply sum_le_sum
      intro i hi
      have h₂ : (2:ℝ) ≤ i := by exact_mod_cast (mem_Ico.mp hi).1
      have h₀ : 0 < (i:ℝ) := by linarith only [h₂]
      have h₁ : 0 < (i:ℝ)-1 := by linarith only [h₂]
      have h := log_le_sub_one_of_pos (div_pos h₁ h₀)
      rw [log_div h₁.ne' h₀.ne',sub_div,div_self h₀.ne'] at h
      simp only [f,Nat.cast_add,Nat.cast_one,add_sub_cancel_right]
      linarith only [h]
    _ ≤ _ := by
      rw [sum_Ico_sub f (show 2 ≤ n+1 by omega)]
      norm_num [f]
      exact log_le_log (Nat.cast_pos.mpr hn) (Nat.floor_le hp₀.le)

private theorem wide_rank {s P : ℝ} (hs : s ≤ 1) (hp : 1 < P) :
    (∑ p ∈ Nat.primesLE ⌊P⌋₊, rank s p) ≤ P^(1-s) * log P := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wide_harmonic hp)
    (rpow_nonneg (zero_lt_one.trans hp).le (1-s)))
  rw [mul_sum]
  refine sum_le_sum fun p h => ?_
  obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp h
  have h₀ : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
  have hP := (Nat.le_floor_iff (zero_lt_one.trans hp).le).mp hle
  rw [rank,show -s = 1-s-1 by ring,rpow_sub_one h₀.ne',mul_one_div]
  exact div_le_div_of_nonneg_right (rpow_le_rpow h₀.le hP (sub_nonneg.mpr hs)) h₀.le

theorem euler_bound_wide {d : ℝ} (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ s P : ℝ, d ≤ s → s ≤ 1 → 1 < P →
      Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank s) ≤
        exp (C * log P * P^(1-s)) := by
  let q := (2:ℝ)^(-d)
  have hq : q < 1 := rpow_lt_one_of_one_lt_of_neg (by norm_num) (neg_neg_of_pos hd)
  let C := 1/(1-q)
  have hC : 0 < C := one_div_pos.mpr (sub_pos.mpr hq)
  refine ⟨C,hC,?_⟩
  intro s P hs hs' hp
  have hmax {p : ℕ} (h : p ∈ Nat.primesLE ⌊P⌋₊) : rank s p ≤ q := by
    have hpr := (Nat.mem_primesLE.mp h).2
    have hp₁ : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hpr.one_le
    have hp₂ : 2 ≤ (p:ℝ) := by exact_mod_cast hpr.two_le
    exact (rpow_le_rpow_of_exponent_le hp₁ (neg_le_neg hs)).trans
      (rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) hp₂ (neg_nonpos.mpr hd.le))
  rw [Shell.Rankin.euler,prod_map_toList]
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊P⌋₊, exp (C * rank s p) := by
      apply prod_le_prod₀
      · exact fun _ h => inv_nonneg.mpr (sub_nonneg.mpr ((hmax h).trans hq.le))
      · intro p h
        have hr := hmax h
        have h₀ : 0 ≤ rank s p := rpow_nonneg (Nat.cast_nonneg p) _
        have hc : 1 ≤ C * (1-rank s p) := by
          unfold C
          rw [one_div,inv_mul_eq_div,le_div_iff₀ (sub_pos.mpr hq)]
          linarith only [hr]
        refine le_trans ?_ (add_one_le_exp _)
        rw [← one_div,div_le_iff₀ (sub_pos.mpr (hr.trans_lt hq))]
        linarith only [mul_le_mul_of_nonneg_left hc h₀]
    _ ≤ _ := by
      rw [← exp_sum,← mul_sum,exp_le_exp]
      exact (mul_le_mul_of_nonneg_left (wide_rank hs' hp) hC.le).trans_eq (by ring)

end ShellAnalysis.Paper2
