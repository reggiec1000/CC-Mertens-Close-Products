import ShellAnalysis.PrimeMass
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Analysis.PSeries

/-! # Paper 1, §6. The elementary first estimate of Mertens

Compare the logarithm of the factorial of the integer part of x with
x log x. In the prime factorization each valuation lies between
x/p - 1 and x/(p-1). Chebyshev bounds the total rounding error, and
the difference between the two reciprocal weights is summable. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

private theorem psi_factorial_identity (a : ℝ) :
    log (⌊exp a⌋₊.factorial : ℝ) =
      ∑ p ∈ primeCutoff a, (⌊exp a⌋₊.factorial.factorization p : ℝ) * log p := by
  let n := ⌊exp a⌋₊
  have hs : n.factorial.factorization.support = primeCutoff a := by
    ext p
    rw [Nat.support_factorization,Nat.mem_primeFactors,mem_primeCutoff,
      and_iff_left (Nat.factorial_ne_zero _)]
    exact and_congr_right fun hp => hp.dvd_factorial.trans (Nat.le_floor_iff (exp_pos a).le)
  have he : (∏ p ∈ primeCutoff a, p ^ (n.factorial.factorization p)) = n.factorial := by
    rw [← hs]
    exact Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero _)
  have hc : (∏ p ∈ primeCutoff a, (p:ℝ) ^ (n.factorial.factorization p)) = n.factorial :=
    by exact_mod_cast he
  change log (n.factorial : ℝ) = _
  rw [← hc,log_prod]
  · exact sum_congr rfl fun p _ => log_pow _ _
  · exact fun p hp => pow_ne_zero _ (Nat.cast_pos.mpr (mem_primeCutoff.mp hp).1.pos).ne'

private theorem psi_log_bounds {x : ℝ} (hx : 1 ≤ x) :
    x * log x - 2*x ≤ log (⌊x⌋₊.factorial : ℝ) ∧
    log (⌊x⌋₊.factorial : ℝ) ≤ x * log x := by
  have hx₀ := zero_lt_one.trans_le hx
  have hpos := Nat.cast_pos (α := ℝ) |>.mpr (Nat.factorial_pos ⌊x⌋₊)
  have hfloor := Nat.floor_le hx₀.le
  have hlog := log_nonneg hx
  constructor
  · have h := log_le_log (by positivity) (pow_div_factorial_le_exp x hx₀.le ⌊x⌋₊)
    rw [log_div (by positivity) hpos.ne',log_pow,log_exp] at h
    linarith only [h,log_le_self hx₀.le,
      mul_le_mul_of_nonneg_right (Nat.lt_floor_add_one x).le hlog]
  · have hpow : (⌊x⌋₊.factorial : ℝ) ≤ (⌊x⌋₊ : ℝ)^⌊x⌋₊ :=
      by exact_mod_cast Nat.factorial_le_pow ⌊x⌋₊
    have h := log_le_log hpos (hpow.trans (pow_le_pow_left₀ (by positivity) hfloor _))
    rw [log_pow] at h
    exact h.trans (mul_le_mul_of_nonneg_right hfloor hlog)

private theorem psi_factor_bounds {p : ℕ} (hp : p.Prime) {x : ℝ} (hx : 0 ≤ x) :
    x / p ≤ (⌊x⌋₊.factorial.factorization p : ℝ) + 1 ∧
    (⌊x⌋₊.factorial.factorization p : ℝ) ≤ x / (p-1:ℝ) := by
  let n := ⌊x⌋₊
  have hp₁ : 1 < (p:ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  have hp₀ := zero_lt_one.trans hp₁
  constructor
  · have hbase : n / p ≤ n.factorial.factorization p := by
      rw [Nat.factorization_factorial hp (show Nat.log p n < Nat.log p n + 2 by omega)]
      simpa only [pow_one] using single_le_sum (f := fun i => n / p^i)
        (fun _ _ => Nat.zero_le _) (show 1 ∈ Ico 1 (Nat.log p n+2) by simp)
    have hnat : n < (n.factorial.factorization p + 1) * p :=
      (Nat.div_lt_iff_lt_mul hp.pos).mp (Nat.lt_succ_of_le hbase)
    refine (div_le_iff₀ hp₀).mpr ((Nat.lt_floor_add_one x).le.trans ?_)
    exact_mod_cast Nat.succ_le_of_lt hnat
  · have hnat : (p-1) * n.factorial.factorization p ≤ n := by
      rw [Nat.sub_one_mul_factorization_factorial hp]
      exact Nat.sub_le _ _
    have hcast := Nat.cast_le (α := ℝ) |>.mpr hnat
    rw [Nat.cast_mul,Nat.cast_sub hp.one_le,Nat.cast_one,mul_comm] at hcast
    exact (le_div_iff₀ (sub_pos.mpr hp₁)).mpr (hcast.trans (Nat.floor_le hx))

private theorem psi_tail {p : ℝ} (hp : 2 ≤ p) :
    log p/(p-1) ≤ log p/p + 4 * (1 / p^(3/2:ℝ)) := by
  have hp₀ : 0 < p := by linarith only [hp]
  have hp₁ : 0 < p-1 := by linarith only [hp]
  have hlog := log_le_rpow_div hp₀.le (by norm_num : (0:ℝ) < 1/2)
  have hmul := mul_le_mul_of_nonneg_right hlog (rpow_pos_of_pos hp₀ (3/2)).le
  rw [div_mul_eq_mul_div,← rpow_add hp₀,show (1/2:ℝ)+3/2=2 by norm_num,rpow_two] at hmul
  field_simp
  linarith only [hmul,mul_le_mul_of_nonneg_right hp hp₀.le]

private theorem psi_primes_upper {a : ℝ} (ha : 1 ≤ a) :
    (∑ p ∈ primeCutoff a, log p / (p:ℝ)) ≤ a + log 4 := by
  have he := exp_pos a
  have hb := (psi_log_bounds (one_le_exp_iff.mpr (zero_le_one.trans ha))).2
  rw [log_exp, psi_factorial_identity] at hb
  have ht := Chebyshev.theta_le_log4_mul_x he.le
  rw [Chebyshev.theta_eq_sum_primesLE,Nat.primesLE_eq_filter_Icc_one] at ht
  change (∑ p ∈ primeCutoff a, log p) ≤ log 4 * exp a at ht
  apply le_of_mul_le_mul_left _ he
  calc
    _ ≤ ∑ p ∈ primeCutoff a, ((⌊exp a⌋₊.factorial.factorization p : ℝ)*log p + log p) := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun p h => ?_
      have h₁ := (psi_factor_bounds (mem_primeCutoff.mp h).1 he.le).1
      rw [show exp a * (log p / p) = exp a / p * log p by ring]
      simpa only [add_mul,one_mul] using mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg p)
    _ ≤ _ := by rw [sum_add_distrib]; linarith only [hb,ht]

theorem prime_log_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ a : ℝ, 1 ≤ a →
      |(∑ p ∈ primeCutoff a, log p / (p:ℝ)) - a| ≤ C := by
  let f := fun p : ℕ => 4 * (1 / (p:ℝ)^(3/2:ℝ))
  have hs : Summable f := (summable_one_div_nat_rpow.mpr
    (show (1:ℝ) < 3/2 by norm_num)).mul_left 4
  have hf : ∀ p, 0 ≤ f p := by intro p; unfold f; positivity
  have hC : 0 ≤ ∑' p, f p := tsum_nonneg hf
  have h₄ : 0 ≤ log 4 := by positivity
  refine ⟨2 + (∑' p, f p) + log 4, by positivity, ?_⟩
  intro a ha
  refine abs_le.mpr ⟨?_,by linarith only [psi_primes_upper ha,hC]⟩
  have he := exp_pos a
  have hb := (psi_log_bounds (one_le_exp_iff.mpr (zero_le_one.trans ha))).1
  rw [log_exp, psi_factorial_identity] at hb
  have hsum : (∑ p ∈ primeCutoff a, (⌊exp a⌋₊.factorial.factorization p : ℝ) * log p) ≤
      exp a * (∑ p ∈ primeCutoff a, (log p / (p:ℝ) + f p)) := by
    rw [Finset.mul_sum]
    refine sum_le_sum fun p h => ?_
    have hp := (mem_primeCutoff.mp h).1
    have h₁ := (psi_factor_bounds hp he.le).2
    refine (mul_le_mul_of_nonneg_right h₁ (log_natCast_nonneg p)).trans ?_
    rw [div_mul_eq_mul_div, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (psi_tail (p := (p:ℝ)) (by exact_mod_cast hp.two_le)) he.le
  rw [sum_add_distrib] at hsum
  have hsmall := hs.sum_le_tsum (primeCutoff a) (fun p _ => hf p)
  have hlow : a-2 ≤ (∑ p ∈ primeCutoff a, log p / (p:ℝ)) + ∑ p ∈ primeCutoff a, f p := by
    apply le_of_mul_le_mul_left _ he
    linarith only [hb,hsum]
  linarith only [hlow,hsmall,h₄]

end ShellAnalysis.V08
