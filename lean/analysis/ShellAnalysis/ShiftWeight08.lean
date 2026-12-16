import ShellAnalysis.ShiftRankin08
import ShellAnalysis.ShiftEuler08

/-! # Paper 1, §6.1. Weight of all eligible multiples of one conductor

The cutoff is Q = exp L and the prime ceiling is P = exp a. Only the
power d^(−κ) is evaluated at Q/P. Extract the conductor from the
remaining power and sum the quotients by Rankin's method.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.CloseProducts

variable {ps : Finset ℕ} {a L κ B : ℝ} {f : ℕ}

private theorem shift_factor {d : ℕ}
    (ha : 10 ≤ a) (hκ : 0 < κ) (hk : κ ≤ 1/10) (hf : 0 < f)
    (hp : ∀ p ∈ ps, exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : (∑ p ∈ ps, 1/(p:ℝ)) ≤ B)
    (hd : d ∈ jointDivisors ps (exp a) (exp L)) (hfd : f ∣ d) :
    1/(d.totient:ℝ) ≤ exp (2*B + (a - κ*L)) *
      (f:ℝ)^(κ-1) * rank (1-κ) (d/f) := by
  obtain ⟨hI,hlo,hps⟩ := mem_filter.mp hd
  have hd₀ : 0 < (d:ℝ) := Nat.cast_pos.mpr (mem_Icc.mp hI).1
  have hpow : (d:ℝ)^(-κ) ≤ exp (a - κ*L) := by
    rw [← exp_sub] at hlo
    refine (rpow_le_rpow_of_nonpos (exp_pos _) hlo.le (neg_nonpos.mpr hκ.le)).trans ?_
    rw [← Real.exp_mul, exp_le_exp]
    linarith only [ha,mul_le_mul_of_nonneg_right hk (show 0 ≤ a by linarith)]
  have hsplit : (f:ℝ)^(κ-1) * rank (1-κ) (d/f) = (d:ℝ)^(κ-1) := by
    rw [rank, neg_sub, ← Real.mul_rpow (Nat.cast_pos.mpr hf).le (Nat.cast_nonneg _),
      ← Nat.cast_mul, Nat.mul_div_cancel' hfd]
  calc
    _ ≤ exp (2*B) / d := shift_totient ha hp hm hps
    _ = exp (2*B) * (d:ℝ)^(-κ) * (d:ℝ)^(κ-1) := by
      rw [mul_assoc, ← Real.rpow_add hd₀, show -κ + (κ-1) = -1 by ring, Real.rpow_neg_one,
        div_eq_mul_inv]
    _ ≤ exp (2*B) * exp (a - κ*L) * (d:ℝ)^(κ-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by rw [← exp_add, ← hsplit, ← mul_assoc]

theorem shift_weight_exact
    (ha : 10 ≤ a) (hκ : 0 < κ) (hk : κ ≤ 1/10) (hf : 0 < f)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : (∑ p ∈ ps, 1/(p:ℝ)) ≤ B) :
    (∑ d ∈ jointDivisors ps (exp a) (exp L), if f ∣ d then 1/(d.totient:ℝ) else 0) ≤
      exp (a - κ*L + 10*exp (κ*a)*B) * (f:ℝ)^(κ-1) := by
  let A := exp (2*B + (a - κ*L)) * (f:ℝ)^(κ-1)
  have hs : 0 < 1-κ := by linarith
  have hB : 0 ≤ B := (sum_nonneg (fun _ _ => by positivity)).trans hm
  have he : B ≤ exp (κ*a)*B := le_mul_of_one_le_left hB
    (one_le_exp_iff.mpr (mul_nonneg hκ.le (by linarith)))
  calc
    _ ≤ A * ∑ d ∈ jointDivisors ps (exp a) (exp L),
        if f ∣ d then rank (1-κ) (d/f) else 0 := by
      rw [mul_sum]
      refine sum_le_sum fun d hd => ?_
      by_cases h : f ∣ d
      · rw [ite_eq_left h,ite_eq_left h]
        exact shift_factor ha hκ hk hf (fun p h => (hp p h).2) hm hd h
      · rw [ite_eq_right h,ite_eq_right h,mul_zero]
    _ ≤ A * exp (2*exp (κ*a)*B) :=
      mul_le_mul_of_nonneg_left
        ((shift_rankin (fun p h => (hp p h).1) hf hs).trans
          (shift_euler ha hκ.le hk (fun p h => (hp p h).2) hm)) (by unfold A; positivity)
    _ ≤ _ := by
      unfold A
      rw [mul_right_comm, ← exp_add]
      exact mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by linarith only [he,hB])) (by positivity)

theorem shift_weight
    (ha : 10 ≤ a) (hκ : 0 < κ) (hk : κ ≤ 1/10) (hf : 0 < f)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(3/4)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hm : (∑ p ∈ ps, 1/(p:ℝ)) ≤ B) :
    (∑ d ∈ jointDivisors ps (exp a) (exp L), if f ∣ d then 1/(d.totient:ℝ) else 0) ≤
      exp (a - κ*L + 10*exp (κ*a)*B) * (f:ℝ)^(-(9/10:ℝ)) := by
  refine (shift_weight_exact ha hκ hk hf hp hm).trans
    (mul_le_mul_of_nonneg_left ?_ (exp_pos _).le)
  exact rpow_le_rpow_of_exponent_le (show (1:ℝ) ≤ f by exact_mod_cast hf) (by linarith)

end ShellAnalysis.V08
