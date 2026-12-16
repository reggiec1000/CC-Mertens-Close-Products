import ShellAnalysis.Rankin08
import Mathlib.Data.Nat.Totient

/-! # Paper 1, §6.1. Bounding both Euler products

The Rankin factors use the harmonic mass of the prime pool. The case
κ = 0 on the prime divisors of d gives the reciprocal totient bound
without charging repeated factors.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.CloseProducts

variable {ps : Finset ℕ} {a κ B : ℝ}

private theorem shift_local {p : ℕ} (ha : 10 ≤ a) (hκ : 0 ≤ κ) (hk : κ ≤ 1/10)
    (hp : exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    rank (1-κ) p ≤ exp (κ*a) / p ∧ exp (κ*a) / p ≤ 1/2 := by
  have hp₀ := (exp_pos _).trans_le hp.1
  constructor
  · rw [rank, neg_sub, rpow_sub_one hp₀.ne']
    apply div_le_div_of_nonneg_right _ hp₀.le
    exact (rpow_le_rpow hp₀.le hp.2 hκ).trans_eq (by rw [← Real.exp_mul, mul_comm a κ])
  · rw [div_le_div_iff₀ hp₀ (by norm_num : (0:ℝ) < 2), one_mul]
    refine (mul_le_mul_of_nonneg_left (show 2 ≤ exp 1 by linarith [add_one_le_exp 1])
      (exp_pos _).le).trans ?_
    rw [← exp_add]
    refine (exp_le_exp.mpr ?_).trans hp.1
    linarith only [ha, mul_le_mul_of_nonneg_right hk (by linarith : 0 ≤ a)]

theorem shift_euler (ha : 10 ≤ a) (hκ : 0 ≤ κ) (hk : κ ≤ 1/10)
    (hp : ∀ p ∈ ps, exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : (∑ p ∈ ps, 1/(p:ℝ)) ≤ B) :
    Shell.Rankin.euler ps.toList (rank (1-κ)) ≤ exp (2*exp (κ*a)*B) := by
  refine le_trans ?_ (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hm (by positivity :
    0 ≤ 2*exp (κ*a))))
  rw [Shell.Rankin.euler, prod_map_toList, Finset.mul_sum, Real.exp_sum]
  apply prod_le_prod₀
  · intro p h
    obtain ⟨hx,hu⟩ := shift_local ha hκ hk (hp p h)
    exact inv_nonneg.mpr (by linarith)
  · intro p h
    obtain ⟨hx,hu⟩ := shift_local ha hκ hk (hp p h)
    let x := rank (1-κ) p
    have hx₀ : 0 ≤ x := Real.rpow_nonneg (Nat.cast_nonneg _) _
    have hx₁ : x ≤ 1/2 := hx.trans hu
    calc
      _ ≤ 1 + 2*x := by
        rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - rank (1-κ) p)]
        change 1 ≤ (1+2*x)*(1-x)
        nlinarith [mul_nonneg hx₀ (sub_nonneg.mpr hx₁)]
      _ ≤ 2 * exp (κ*a) * (1 / (p:ℝ)) + 1 := by
        rw [mul_one_div, mul_div_assoc]
        change x ≤ _ at hx
        linarith
      _ ≤ _ := add_one_le_exp _

theorem shift_totient {d : ℕ} (ha : 10 ≤ a)
    (hp : ∀ p ∈ ps, exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : (∑ p ∈ ps, 1/(p:ℝ)) ≤ B) (hd : d.primeFactors ⊆ ps) :
    1/(d.totient:ℝ) ≤ exp (2*B) / d := by
  have hm' : (∑ p ∈ d.primeFactors, 1/(p:ℝ)) ≤ B :=
    (sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)).trans hm
  have he := shift_euler ha (le_refl 0) (by norm_num)
    (fun p h => hp p (hd h)) hm'
  rw [zero_mul,exp_zero,mul_one,Shell.Rankin.euler,prod_map_toList] at he
  simp only [rank, sub_zero, Real.rpow_neg_one] at he
  have hφ := congrArg (fun x : ℚ => (x:ℝ)) (Nat.totient_eq_mul_prod_factors d)
  push_cast at hφ
  rw [hφ, one_div, mul_inv, ← prod_inv_distrib, div_eq_mul_inv, mul_comm]
  exact mul_le_mul_of_nonneg_right he (by positivity)

end ShellAnalysis.V08
