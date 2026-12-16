import ShellAnalysis.CloseProducts
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper 2, Lemma 2.4. A uniform Euler product bound

Use the comparison with all integers at a slightly shifted exponent.
The resulting cost exp(100 P^(1-s)) is sufficient for the upper count
with an arbitrary fixed positive error in the exponent.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset ShellAnalysis.CloseProducts

private theorem quarter_power {x t : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) (ht : 1/4 ≤ t) :
    1-x ≤ 4*(1-x^t) := by
  let z := x ^ (1/4:ℝ)
  have hz : z^4 = x := by
    rw [show z = x ^ (1/4:ℝ) from rfl, ← rpow_mul_natCast hx,
      show (1/4:ℝ)*((4:ℕ):ℝ) = 1 by norm_num, rpow_one]
  have h : x^t ≤ z := rpow_le_rpow_of_exponent_ge' hx hx' (by norm_num) ht
  have hpoly := mul_nonneg (sq_nonneg (z-1)) (show 0 ≤ (z+1)^2+2 by positivity)
  linarith only [h,hz,hpoly]

private theorem power_diff {n s : ℝ} (hn : 1 ≤ n) (hs : s ≤ 3/4) :
    n^(-s) ≤ 4 * (n^(1-s) - (n-1)^(1-s)) := by
  have hn₀ : 0 < n := zero_lt_one.trans_le hn
  have hx₀ : 0 ≤ (n-1)/n := div_nonneg (sub_nonneg.mpr hn) hn₀.le
  have hx : (n-1)/n ≤ 1 := (div_le_one hn₀).mpr (by linarith)
  have h := quarter_power hx₀ hx (show 1/4 ≤ 1-s by linarith)
  rw [show 1 - (n-1)/n = 1/n by field_simp; ring,
    div_rpow (sub_nonneg.mpr hn) hn₀.le] at h
  have h' := mul_le_mul_of_nonneg_left h (rpow_nonneg hn₀.le (1-s))
  rw [mul_one_div, mul_left_comm, mul_sub, mul_one,
    mul_div_cancel₀ _ (rpow_pos_of_pos hn₀ (1-s)).ne'] at h'
  rwa [show -s = 1-s-1 by ring, rpow_sub_one hn₀.ne']

private theorem rank_prime {p : ℕ} {s : ℝ} (hs : 1/3 ≤ s) (hp : p.Prime) :
    rank s p ≤ 4/5 := by
  have h₀ : 1 ≤ (p:ℝ) := Nat.one_le_cast.mpr hp.one_le
  have h₂ : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have h : (2:ℝ)^(-(1/3:ℝ)) ≤ 4/5 := by
    by_contra! h
    have hu := pow_lt_pow_left₀ h (by norm_num : (0:ℝ) ≤ 4/5) (by decide : (3:ℕ) ≠ 0)
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
      show -(1/3:ℝ)*((3:ℕ):ℝ) = -1 by norm_num, rpow_neg_one] at hu
    norm_num at hu
  exact (rpow_le_rpow_of_exponent_le h₀ (neg_le_neg hs)).trans
    ((rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<2) h₂ (by norm_num)).trans h)

theorem prime_power_sum {s : ℝ} (hs : s ≤ 3/4) (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, rank s p ≤ 4 * (N:ℝ)^(1-s) := by
  let f (i : ℕ) := ((i:ℝ)-1)^(1-s)
  have hsub : Nat.primesLE N ⊆ Ico 1 (N+1) := by
    intro p hp
    obtain ⟨hle,hpr⟩ := Nat.mem_primesLE.mp hp
    exact mem_Ico.mpr ⟨hpr.one_le, Nat.lt_succ_of_le hle⟩
  calc
    _ ≤ ∑ n ∈ Ico 1 (N+1), rank s n :=
      sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => rpow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ ∑ n ∈ Ico 1 (N+1), 4*(f (n+1)-f n) := by
      apply sum_le_sum
      intro n hn
      simp only [f, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
      exact power_diff (Nat.one_le_cast.mpr (mem_Ico.mp hn).1) hs
    _ = _ := by
      rw [← mul_sum, sum_Ico_sub f (show 1 ≤ N+1 by omega)]
      simp only [f,Nat.cast_one,sub_self,zero_rpow (by linarith : 1-s ≠ 0),sub_zero,
        Nat.cast_add,add_sub_cancel_right]

theorem euler_bound {s P : ℝ} (hs : 1/3 ≤ s) (hs' : s ≤ 3/4) (hp : 1 ≤ P) :
    Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank s) ≤ exp (100 * P^(1-s)) := by
  rw [Shell.Rankin.euler, prod_map_toList]
  have hp₀ := zero_le_one.trans hp
  calc
    _ ≤ ∏ p ∈ Nat.primesLE ⌊P⌋₊, exp (5 * rank s p) := by
      apply prod_le_prod₀
      · intro p h
        have hpr := rank_prime hs (Nat.mem_primesLE.mp h).2
        exact inv_nonneg.mpr (by linarith)
      · intro p h
        have hpr := rank_prime hs (Nat.mem_primesLE.mp h).2
        have hx : 0 ≤ rank s p := rpow_nonneg (Nat.cast_nonneg p) _
        refine le_trans ?_ (add_one_le_exp _)
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - rank s p)]
        nlinarith [mul_nonneg hx (sub_nonneg.mpr hpr)]
    _ ≤ _ := by
      rw [← exp_sum, ← mul_sum, exp_le_exp]
      have h₁ := rpow_le_rpow (Nat.cast_nonneg _) (Nat.floor_le hp₀)
        (show 0 ≤ 1-s by linarith)
      linarith only [prime_power_sum hs' ⌊P⌋₊, h₁, rpow_nonneg hp₀ (1-s)]

end ShellAnalysis.Paper2
