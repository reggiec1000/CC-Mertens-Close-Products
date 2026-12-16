import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Shell.Aggregate

/-!
# Ordered-tuple expansion of an even prime moment

Use the same ordered tuples as in the close-product count. Taking a
Cartesian square before grouping by integer products preserves every
ordering, including tuples with repeated primes.
-/

noncomputable section

namespace ShellAnalysis
open Shell.Examples Shell.Aggregate

def wave (n : ℕ) (t : ℝ) : ℂ :=
  Complex.exp (-(Real.log (n : ℝ) : ℂ) * (t : ℂ) * Complex.I)

def poly (P : ℕ) (c : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ p ∈ (primes P).toFinset, c p * wave p t

theorem norm_wave (n : ℕ) (t : ℝ) : ‖wave n t‖ = 1 := by
  simp [wave, Complex.norm_exp, Complex.mul_re, Complex.mul_im, -Complex.natCast_log]

theorem wave_mul {m n : ℕ} (hm : 0 < m) (hn : 0 < n) (t : ℝ) :
    wave (m * n) t = wave m t * wave n t := by
  have hm' : (m : ℝ) ≠ 0 := (Nat.cast_pos.mpr hm).ne'
  have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  simp only [wave, Nat.cast_mul, Real.log_mul hm' hn', Complex.ofReal_add,
    neg_add, add_mul, Complex.exp_add]

private theorem tuple_eval (xs : List ℕ) (h : 0 < xs.prod) (c : ℕ → ℂ) (t : ℝ) :
    Shell.Coefficients.tupleWeight (fun p => c p * wave p t) xs =
      (xs.map c).prod * wave xs.prod t := by
  unfold Shell.Coefficients.tupleWeight
  induction xs with
  | nil => simp [wave]
  | cons p xs ih =>
    rw [List.prod_cons] at h
    have hp := Nat.pos_of_mul_pos_right h
    have hx := Nat.pos_of_mul_pos_left h
    simp only [List.map_cons, List.prod_cons, ih hx, wave_mul hp hx]
    exact mul_mul_mul_comm _ _ _ _

theorem poly_pow (P r : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    poly P c t ^ r = ∑ xs ∈ (tuples P r).toFinset, (xs.map c).prod * wave xs.prod t := by
  have nd := Shell.Coefficients.tuples_nodup (primes_nodup P) r
  rw [poly, List.sum_toFinset _ (primes_nodup P), List.sum_toFinset _ nd]
  change Shell.Finite.total (primes P) (fun p => c p * wave p t) ^ r =
    Shell.Finite.total (tuples P r) (fun xs => (xs.map c).prod * wave xs.prod t)
  rw [← Shell.Coefficients.total_tuples]
  exact Shell.Finite.congr _ (fun xs hx => tuple_eval xs (tuple_pos hx) c t)

theorem square_finset (P r : ℕ) :
    (square P r).toFinset = (tuples P r).toFinset ×ˢ (tuples P r).toFinset := by
  ext ⟨xs, ys⟩
  simp [square]

/-- The exact expansion used before integration against the majorant. -/
theorem expand_square (P r : ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (↑(‖poly P c t‖^(2*r)) : ℂ) = ∑ z ∈ (square P r).toFinset,
      ((z.1.map c).prod * star (z.2.map c).prod) *
        (wave z.1.prod t * star (wave z.2.prod t)) := by
  rw [Nat.mul_comm 2 r, pow_mul, ← norm_pow, Complex.sq_norm, ← Complex.mul_conj,
    poly_pow, map_sum, Finset.sum_mul, square_finset, Finset.sum_product]
  apply Finset.sum_congr rfl
  intro xs _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro ys _
  simp only [Complex.star_def, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- Absorb the reciprocal square root into the coefficient. -/
def scaled (b : ℕ → ℂ) (p : ℕ) : ℂ := b p / (Real.sqrt (p : ℝ) : ℂ)

theorem norm_scaled_le {P : ℕ} (b : ℕ → ℂ) (hb : ∀ p ∈ primes P, ‖b p‖ ≤ 1)
    (p : ℕ) (hp : p ∈ primes P) : ‖scaled b p‖ ≤ Real.sqrt (2 / (P : ℝ)) := by
  obtain ⟨hprime, hlo, hhi⟩ := mem_primes.mp hp
  have hp0 : 0 < p := Nat.zero_lt_one.trans hprime.1
  have hpr : 0 < (p : ℝ) := Nat.cast_pos.mpr hp0
  have hPr : 0 < (P : ℝ) := Nat.cast_pos.mpr (hp0.trans_le hhi)
  rw [scaled, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  calc
    _ ≤ 1 / Real.sqrt (p : ℝ) := div_le_div_of_nonneg_right (hb p hp) (Real.sqrt_nonneg _)
    _ = Real.sqrt (1 / (p : ℝ)) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    _ ≤ _ := by
      apply Real.sqrt_le_sqrt
      rw [div_le_div_iff₀ hpr hPr, one_mul]
      exact_mod_cast hlo.le

theorem poly_scaled (P : ℕ) (b : ℕ → ℂ) (t : ℝ) :
    poly P (scaled b) t =
      ∑ p ∈ (primes P).toFinset, b p / (p : ℂ) ^ ((1 : ℂ)/2 + (t : ℂ) * Complex.I) := by
  unfold poly
  apply Finset.sum_congr rfl
  intro p hp
  have hp0 : 0 < p := Nat.zero_lt_one.trans (mem_primes.mp (List.mem_toFinset.mp hp)).1.1
  have hp' : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp0.ne'
  have hhalf : (Real.sqrt (p : ℝ) : ℂ) = (p : ℂ) ^ ((1 : ℂ)/2) := by
    rw [Real.sqrt_eq_rpow, Complex.ofReal_cpow (Nat.cast_nonneg p),
      Complex.ofReal_natCast, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [scaled, hhalf, Complex.cpow_add _ _ hp', Complex.cpow_def_of_ne_zero hp' (t * Complex.I),
    wave, Complex.natCast_log, neg_mul, neg_mul, mul_assoc, Complex.exp_neg,
    div_mul_eq_div_div, div_eq_mul_inv _ (Complex.exp _)]

end ShellAnalysis
