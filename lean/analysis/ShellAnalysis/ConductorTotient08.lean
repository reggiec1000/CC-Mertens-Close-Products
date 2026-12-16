import ShellAnalysis.SplitProduct08
import ShellAnalysis.Total08
import ShellAnalysis.CloseProducts

/-! # Paper 1, §4.3. Reciprocal totient above a conductor

Use a fixed number of factors for the moduli. Only the power d^(−κ)
is estimated at the lower endpoint of the product band. The remaining
weight splits between the conductor and a Rankin weight on the quotient.
-/
namespace ShellAnalysis.V08
open Finset Real V07 ShellAnalysis.CloseProducts

theorem factors_le {ps : Finset ℕ} {ℓ d : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hd : d ∈ bandProducts ps ℓ) :
    d.primeFactors.card ≤ ℓ :=
  d.primeFactorsList.toFinset_card_le.trans_eq (band_length hp hd)

private theorem totient_list (L : List ℕ) (hp : ∀ p ∈ L, Nat.Prime p) :
    L.prod ≤ 2^L.length * L.prod.totient := by
  induction L with
  | nil => simp
  | cons p L ih =>
    obtain ⟨hp,hL⟩ := List.forall_mem_cons.mp hp
    have h : p ≤ 2 * p.totient := by
      rw [Nat.totient_prime hp]
      have := hp.two_le
      omega
    rw [List.prod_cons, List.length_cons, pow_succ']
    refine (Nat.mul_le_mul h (ih hL)).trans ?_
    rw [mul_mul_mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.totient_super_multiplicative _ _)

theorem conductor_factor {ps : Finset ℕ} {ℓ d f : ℕ} {a J κ : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a)
    (hd : d ∈ bandProducts ps ℓ) (hf : 0 < f) (hfd : f ∣ d) (hk : 0 ≤ κ) :
    1 / (d.totient : ℝ) ≤ (2:ℝ)^ℓ * exp (-(ℓ:ℝ)*(a*(1-4/J))*κ) *
      (f:ℝ)^(κ-1) * rank (1-κ) (d/f) := by
  have hlo := (bandProduct_size (fun p h => (hp p h).2) hd).1
  rw [← exp_natCast_mul] at hlo
  have hd₀ : 0 < (d:ℝ) := (exp_pos _).trans_le hlo
  have hp₀ : 0 < d := Nat.cast_pos.mp hd₀
  have hφ : 0 < (d.totient:ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hp₀)
  have ht : d ≤ 2^ℓ * d.totient := by
    have h := totient_list d.primeFactorsList (fun _ hx => Nat.prime_of_mem_primeFactorsList hx)
    rwa [Nat.prod_primeFactorsList hp₀.ne', band_length (fun p h => (hp p h).1) hd] at h
  have hpow : (d:ℝ)^(-κ) ≤ exp (-(ℓ:ℝ)*(a*(1-4/J))*κ) := by
    refine (rpow_le_rpow_of_nonpos (exp_pos _) hlo (neg_nonpos.mpr hk)).trans_eq ?_
    rw [← Real.exp_mul]
    congr 1
    ring
  have hsplit : (f:ℝ)^(κ-1) * rank (1-κ) (d/f) = (d:ℝ)^(κ-1) := by
    rw [rank, neg_sub, ← Real.mul_rpow (Nat.cast_pos.mpr hf).le (Nat.cast_nonneg _),
      ← Nat.cast_mul, Nat.mul_div_cancel' hfd]
  calc
    _ ≤ (2:ℝ)^ℓ / d := by
      rw [div_le_div_iff₀ hφ hd₀, one_mul]
      exact_mod_cast ht
    _ = (2:ℝ)^ℓ * (d:ℝ)^(-κ) * (d:ℝ)^(κ-1) := by
      rw [mul_assoc, ← Real.rpow_add hd₀, show -κ + (κ-1) = -1 by ring, Real.rpow_neg_one,
        div_eq_mul_inv]
    _ ≤ (2:ℝ)^ℓ * exp (-(ℓ:ℝ)*(a*(1-4/J))*κ) * (d:ℝ)^(κ-1) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow (by positivity)) (by positivity)
    _ = _ := by rw [← hsplit, ← mul_assoc]

end ShellAnalysis.V08
