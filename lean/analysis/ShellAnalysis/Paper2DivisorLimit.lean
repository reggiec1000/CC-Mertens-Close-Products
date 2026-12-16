import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Uniform divisor bound for Paper 2, §3.1

For any positive exponent δ, the factor e+1 costs at most p^(δe)
above a fixed prime cutoff. Below it, Bernoulli's inequality costs a
fixed factor per prime, independent of the exponent e.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset

private theorem small_prime_factor {a : ℝ} (ha : 1 < a) (e : ℕ) :
    (e:ℝ) + 1 ≤ (1 + 1/(a-1)) * a^e := by
  have hd := sub_pos.mpr ha
  have h : (e:ℝ) ≤ a^e / (a-1) := by
    apply (le_div_iff₀ hd).mpr
    linarith only [one_add_mul_sub_le_pow (show -1 ≤ a by linarith) e]
  rw [add_mul, one_mul, div_mul_eq_mul_div, one_mul]
  linarith only [h, one_le_pow₀ ha.le (n := e)]

private theorem prime_prod_power (s : Finset ℕ) (v : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ s, ((p:ℝ)^δ)^(v p)) = ((∏ p ∈ s, (p:ℝ)^(v p)) : ℝ)^δ := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hp ih =>
    rw [prod_insert hp, prod_insert hp, ih, mul_rpow (by positivity) (by positivity),
      ← rpow_mul_natCast (Nat.cast_nonneg p), mul_comm δ, rpow_natCast_mul (Nat.cast_nonneg p)]

/-- The divisor bound at every positive integer, with one uniform constant. -/
theorem divisor_power {δ : ℝ} (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℕ, 0 < t → (t.divisors.card:ℝ) ≤ C * (t:ℝ)^δ := by
  let a : ℝ := (2:ℝ)^δ
  have ha : 1 < a := one_lt_rpow (by norm_num) hd
  let c := 1 + 1/(a - 1)
  have hc : 1 ≤ c := le_add_of_nonneg_right (div_nonneg zero_le_one (sub_nonneg.mpr ha.le))
  have htend : Tendsto (fun n : ℕ => (n:ℝ)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_natCast_atTop_atTop
  obtain ⟨m,hm⟩ := eventually_atTop.1 (htend.eventually_ge_atTop 2)
  refine ⟨c^m, pow_pos (zero_lt_one.trans_le hc) _, ?_⟩
  intro t ht
  have hc' : (∏ p ∈ t.primeFactors, if p < m then c else 1) ≤ c^m := by
    rw [← prod_filter (fun p : ℕ => p < m) (fun _ => c), prod_const]
    apply pow_le_pow_right₀ hc
    exact (card_le_card (show t.primeFactors.filter (· < m) ⊆ range m from
      fun _ hp => mem_range.mpr (mem_filter.mp hp).2)).trans_eq (card_range _)
  have ht' : (∏ p ∈ t.primeFactors, (p:ℝ)^t.factorization p) = (t:ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization ht.ne').symm
  rw [Nat.card_divisors ht.ne', Nat.cast_prod]
  calc
    _ ≤ ∏ p ∈ t.primeFactors, (if p < m then c else 1) * ((p:ℝ)^δ)^t.factorization p := by
      apply prod_le_prod₀ (fun p _ => Nat.cast_nonneg _)
      intro p hp
      rw [Nat.cast_add, Nat.cast_one]
      have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      split_ifs with h
      · exact (small_prime_factor ha _).trans (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by positivity) (rpow_le_rpow (by norm_num) hp₂ hd.le) _)
          (zero_le_one.trans hc))
      · rw [one_mul]
        have h₂ : 2 ≤ (p:ℝ)^δ := hm p (le_of_not_gt h)
        refine le_trans ?_ (pow_le_pow_left₀ (by norm_num) h₂ _)
        linarith only [one_add_mul_sub_le_pow (show (-1:ℝ) ≤ 2 by norm_num) (t.factorization p)]
    _ ≤ c^m * (t:ℝ)^δ := by
      rw [prod_mul_distrib, prime_prod_power, ht']
      exact mul_le_mul_of_nonneg_right hc' (by positivity)

/-- A common bound for all positive differences and moduli up to N^K. -/
theorem divisor_limit {K ε : ℝ} (hK : 0 < K) (he : 0 < ε) :
    ∀ᶠ N : ℝ in atTop, ∀ t : ℕ, 0 < t → (t:ℝ) ≤ N^K → (t.divisors.card:ℝ) ≤ N^ε := by
  let δ := (ε/2)/K
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨C,hC,h⟩ := divisor_power hd
  filter_upwards [eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (half_pos he)).eventually_ge_atTop C] with N hN hCN
  intro t ht htN
  refine (h t ht).trans ((mul_le_mul hCN
    (rpow_le_rpow (Nat.cast_nonneg _) htN hd.le) (by positivity) (by positivity)).trans_eq ?_)
  rw [← rpow_mul hN.le, show K*δ = ε/2 by exact mul_div_cancel₀ _ hK.ne',
    ← rpow_add hN, add_halves]

end ShellAnalysis.Paper2
