import ShellAnalysis.PrimeData
import Mathlib.NumberTheory.Chebyshev

/-!
# Prime counts, reciprocal totients and the Rankin product

For P ≥ 16 every prime in the smoothing interval is at least √P.
Chebyshev's bound for θ then controls its cardinality. The Euler factor
estimate uses only these counts and the upper bound on k.
-/

noncomputable section
namespace ShellAnalysis.PrimeBounds
open Real Shell Shell.Examples ShellAnalysis.CloseProducts

variable {P ℓ : ℕ} {k H : ℝ}

/-- Connect the divisor criterion of the finite core with Mathlib primality. -/
theorem natPrime_iff {p : ℕ} : p.Prime ↔ Factors.IsPrime p := by
  constructor
  · intro hp
    exact ⟨hp.one_lt, fun _ _ => hp.dvd_mul.mp⟩
  · intro hp
    exact Nat.prime_iff.mpr ⟨(zero_lt_one.trans hp.1).ne',
      fun hu => hp.1.ne' (Nat.isUnit_iff.mp hu), fun m n => hp.2 m n⟩

/-- The larger band contains the entire support of the smoothing weight. -/
def smoothPrimes (P : ℕ) : Finset ℕ :=
  (Nat.primesLE (2 * P)).filter fun p => P ≤ 4 * p

theorem in_smoothPrimes {p : ℕ} (hp : p ∈ primes P) : p ∈ smoothPrimes P := by
  obtain ⟨hpr, hl, hu⟩ := mem_primes.mp hp
  exact Finset.mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, natPrime_iff.mpr hpr⟩, by omega⟩

theorem smooth_count (hP : 16 ≤ P) :
    ((smoothPrimes P).card : ℝ) ≤ 12 * P / log P := by
  have hPr : 1 < (P : ℝ) := Nat.one_lt_cast.mpr (by omega)
  apply (le_div_iff₀ (log_pos hPr)).mpr
  calc
    _ = ∑ _p ∈ smoothPrimes P, log P := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ smoothPrimes P, 2 * log p := by
      apply Finset.sum_le_sum
      intro p hp
      have hlo := (Finset.mem_filter.mp hp).2
      have hp4 : 4 ≤ p := by omega
      have hsq : P ≤ p^2 := hlo.trans (by rw [sq]; exact Nat.mul_le_mul_right p hp4)
      have h := log_le_log (zero_lt_one.trans hPr) (Nat.cast_le (α := ℝ) |>.mpr hsq)
      simpa only [Nat.cast_pow, log_pow, Nat.cast_ofNat] using h
    _ ≤ ∑ p ∈ Nat.primesLE (2 * P), 2 * log p := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro p hp _
      exact mul_nonneg zero_le_two (log_nonneg (Nat.one_le_cast.mpr
        (Nat.prime_of_mem_primesLE hp).one_le))
    _ = 2 * Chebyshev.theta ((2 * P : ℕ) : ℝ) := by
      rw [← Finset.mul_sum, Chebyshev.theta_eq_sum_primesLE_log]
    _ ≤ 2 * (log 4 * ((2 * P : ℕ) : ℝ)) :=
      mul_le_mul_of_nonneg_left (Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg _)) zero_le_two
    _ ≤ _ := by
      have h4 : log 4 ≤ 3 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
      rw [Nat.cast_mul, Nat.cast_ofNat]
      nlinarith [mul_le_mul_of_nonneg_right h4 (Nat.cast_nonneg (α := ℝ) P)]

theorem band_count (hP : 16 ≤ P) :
    ((primes P).length : ℝ) ≤ 12 * P / log P := by
  have sub : (primes P).toFinset ⊆ smoothPrimes P :=
    fun _ hp => in_smoothPrimes (List.mem_toFinset.mp hp)
  have h := Finset.card_le_card sub
  rw [List.toFinset_card_of_nodup (Aggregate.primes_nodup P)] at h
  exact (Nat.cast_le.mpr h).trans (smooth_count hP)

private theorem totient_lower (xs : List ℕ) (hb : ∀ p ∈ xs, p ∈ primes P) :
    ((P : ℝ) / 4) ^ xs.length ≤ (xs.prod.totient : ℝ) := by
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hb
    obtain ⟨hp', hband, _⟩ := mem_primes.mp hp
    have hlow : (P : ℝ) / 4 ≤ (p.totient : ℝ) := by
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 4), Nat.totient_prime (natPrime_iff.mpr hp')]
      have hp2 := hp'.1
      exact_mod_cast (show P ≤ (p - 1) * 4 by omega)
    rw [List.length_cons, pow_succ', List.prod_cons]
    refine (mul_le_mul hlow (ih ht) (by positivity) (by positivity)).trans ?_
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (Nat.totient_super_multiplicative _ _)

/-- Repeated factors are allowed, by supermultiplicativity of φ. -/
theorem mass (hP : 0 < P) {d : ℕ} (hd : d ∈ products P ℓ) :
    1 / (d.totient : ℝ) ≤ (4 / (P : ℝ)) ^ ℓ := by
  obtain ⟨xs, hl, rfl, hp, hb⟩ := (products_iff P ℓ d).mp hd
  have h := totient_lower (P := P) xs (fun p h => mem_primes.mpr ⟨hp p h, hb p h⟩)
  rw [hl] at h
  rw [show 4 / (P : ℝ) = ((P : ℝ) / 4)⁻¹ by rw [inv_div], inv_pow, ← one_div]
  exact one_div_le_one_div_of_le (by positivity) h

private theorem rank_half {p : ℕ} (hp : 8 ≤ p) (hk : k ≤ 0.51) :
    rank (1 - k) p ≤ 1 / 2 := by
  have hp' : (2 : ℝ)^3 ≤ p := by norm_num; exact_mod_cast hp
  have hp1 : 1 ≤ (p : ℝ) := Nat.one_le_cast.mpr (by omega)
  calc
    _ ≤ (p : ℝ) ^ (-(1:ℝ)/3) :=
      Real.rpow_le_rpow_of_exponent_le hp1 (by linarith)
    _ ≤ ((2 : ℝ)^3) ^ (-(1:ℝ)/3) :=
      Real.rpow_le_rpow_of_nonpos (by norm_num) hp' (by norm_num)
    _ = _ := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((3 : ℕ) : ℝ) * (-(1:ℝ)/3) = -1 by norm_num,
        Real.rpow_neg_one, one_div]

private theorem rank_size (hk : 0 ≤ k) (he : (P : ℝ)^k = H)
    {p : ℕ} (hp : p ∈ primes P) : rank (1-k) p ≤ 2 * H / P := by
  obtain ⟨hpr, hl, hu⟩ := mem_primes.mp hp
  have hp0 := zero_lt_one.trans hpr.1
  have hp' : 0 < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hP' : 0 < (P : ℝ) := Nat.cast_pos.mpr (hp0.trans_le hu)
  have hh := Real.rpow_le_rpow hp'.le (Nat.cast_le.mpr hu) hk
  rw [he] at hh
  have hH : 0 ≤ H := (Real.rpow_nonneg hp'.le k).trans hh
  rw [rank, neg_sub, Real.rpow_sub_one hp'.ne', div_le_div_iff₀ hp' hP']
  calc
    _ ≤ H * P := mul_le_mul_of_nonneg_right hh hP'.le
    _ ≤ H * (2 * p) := mul_le_mul_of_nonneg_left (by exact_mod_cast hl.le) hH
    _ = _ := by ring

private theorem factor_le {x y : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1/2) (hy : x ≤ y) :
    (1 - x)⁻¹ ≤ exp (2 * y) := by
  calc
    _ ≤ 1 + 2 * x := by
      rw [← one_div, div_le_iff₀ (by linarith : 0 < 1 - x)]
      nlinarith [mul_nonneg hx (sub_nonneg.mpr hx')]
    _ ≤ 2 * y + 1 := by linarith
    _ ≤ _ := Real.add_one_le_exp _

private theorem product_bound (ps : List ℕ) (w : ℕ → ℝ) (y : ℝ)
    (h : ∀ p ∈ ps, 0 ≤ w p ∧ w p ≤ 1/2 ∧ w p ≤ y) :
    Rankin.euler ps w ≤ exp ((ps.length : ℝ) * (2 * y)) := by
  unfold Rankin.euler
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨⟨hx, hx', hy⟩, ht⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.prod_cons, List.length_cons, Nat.cast_succ,
      add_mul, one_mul, Real.exp_add, mul_comm (Real.exp _)]
    exact mul_le_mul_of_nonneg_left (ih ht) (inv_nonneg.mpr (by linarith)) |>.trans
      (mul_le_mul_of_nonneg_right (factor_le hx hx' hy) (Real.exp_pos _).le)

theorem euler (hP : 16 ≤ P) (hk : 0 ≤ k) (hk' : k ≤ 0.51) (he : (P : ℝ)^k = H) :
    Rankin.euler (primes P) (rank (1 - k)) ≤ exp (48 * H / log P) := by
  have hp : 1 < (P : ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hp0 := zero_lt_one.trans hp
  have hH : 0 ≤ H := he ▸ Real.rpow_nonneg hp0.le k
  refine (product_bound _ _ (2 * H / P) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro p h
    have hband := (mem_primes.mp h).2.1
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _, rank_half (by omega) hk', rank_size hk he h⟩
  · apply (mul_le_mul_of_nonneg_right (band_count hP) (by positivity : 0 ≤ 2 * (2 * H / P))).trans
    exact le_of_eq (by field_simp; ring)

end ShellAnalysis.PrimeBounds
