import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt
import Shell.Aggregate

/-!
# Localization of ordered products (§3.2)

A bound on the logarithmic frequency difference cuts the integer pairs
down to the finite list used by the congruence argument. Both orientations
are included. The size estimate for an ordered pair is independent of this
frequency restriction.
-/

namespace ShellAnalysis.Localization
open Shell

variable {P r D : ℕ} {T : ℝ} {xs ys : List ℕ}

/-- The directed form needs only the upper bound for the first integer. -/
theorem gap {x y δ : ℝ} (ht : 0 < T) (hx : 0 < x) (hy : 0 < y)
    (hsize : x ≤ T * δ) (hlog : Real.log x - Real.log y ≤ 1 / T) :
    x - y ≤ δ := by
  have low := Real.one_sub_inv_le_log_of_pos (div_pos hx hy)
  rw [Real.log_div hx.ne' hy.ne', inv_div] at low
  have h := mul_le_mul_of_nonneg_right (low.trans hlog) hx.le
  rw [sub_mul, one_mul, div_mul_cancel₀ _ hx.ne', one_div, inv_mul_eq_div] at h
  exact h.trans ((div_le_iff₀ ht).mpr (by rwa [mul_comm]))

theorem tuple_upper (hx : xs ∈ Aggregate.tuples P r) : (xs.prod : ℝ) ≤ (P : ℝ)^r := by
  obtain ⟨hlen, hmem⟩ := Aggregate.mem_tuples.mp hx
  have hu := (Divisors.prodBounds (P := P) xs
    (fun p h => (Examples.mem_primes.mp (hmem p h)).2)).1
  rw [hlen] at hu
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr hu

private theorem directed {δ : ℝ} (ht : 0 < T) (len : (P : ℝ)^r ≤ T * δ)
    (hx : xs ∈ Aggregate.tuples P r) (hy : ys ∈ Aggregate.tuples P r)
    (hlog : Real.log (xs.prod : ℝ) - Real.log (ys.prod : ℝ) ≤ 1/T) :
    xs.prod - ys.prod ≤ ⌊δ⌋₊ := by
  by_cases h : ys.prod ≤ xs.prod
  · apply Nat.le_floor
    rw [Nat.cast_sub h]
    exact gap ht (Nat.cast_pos.mpr (Aggregate.tuple_pos hx))
      (Nat.cast_pos.mpr (Aggregate.tuple_pos hy)) ((tuple_upper hx).trans len) hlog
  · rw [Nat.sub_eq_zero_of_le (le_of_not_ge h)]
    exact Nat.zero_le _

/-- The cutoff may be real. Taking its floor retains all the integer pairs. -/
theorem close_floor {δ : ℝ} (ht : 0 < T) (len : (P : ℝ)^r ≤ T * δ)
    (hx : xs ∈ Aggregate.tuples P r) (hy : ys ∈ Aggregate.tuples P r)
    (hlog : |Real.log (xs.prod : ℝ) - Real.log (ys.prod : ℝ)| ≤ 1/T) :
    (xs, ys) ∈ Aggregate.closePairs P r ⌊δ⌋₊ := by
  apply Aggregate.mem_closePairs.mpr
  refine ⟨hx, hy, directed ht len hx hy ((le_abs_self _).trans hlog), ?_⟩
  rw [abs_sub_comm] at hlog
  exact directed ht len hy hx ((le_abs_self _).trans hlog)

theorem close (ht : 0 < T) (len : (P : ℝ)^r ≤ T * (D : ℝ))
    (hx : xs ∈ Aggregate.tuples P r) (hy : ys ∈ Aggregate.tuples P r)
    (hlog : |Real.log (xs.prod : ℝ) - Real.log (ys.prod : ℝ)| ≤ 1/T) :
    (xs, ys) ∈ Aggregate.closePairs P r D := by
  simpa only [Nat.floor_natCast] using close_floor ht len hx hy hlog

/-- Bound one tuple without discarding its order or requiring distinct primes. -/
theorem tuple_norm {z : ℝ} (c : ℕ → ℂ) (hz : 0 ≤ z)
    (hc : ∀ p ∈ Examples.primes P, ‖c p‖ ≤ z)
    (hx : xs ∈ Aggregate.tuples P r) :
    ‖(xs.map c).prod‖ ≤ z^r := by
  obtain ⟨hl, hmem⟩ := Aggregate.mem_tuples.mp hx
  rw [← hl]
  clear hl hx
  induction xs with
  | nil => simp
  | cons p xs ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hmem
    rw [List.map_cons, List.prod_cons, norm_mul, List.length_cons, pow_succ']
    exact mul_le_mul (hc p hp) (ih ht) (norm_nonneg _) hz

theorem weight (c : ℕ → ℂ)
    (hc : ∀ p ∈ Examples.primes P, ‖c p‖ ≤ Real.sqrt (2/(P : ℝ)))
    (hx : xs ∈ Aggregate.tuples P r) (hy : ys ∈ Aggregate.tuples P r) :
    ‖(xs.map c).prod‖ * ‖(ys.map c).prod‖ ≤ (2/(P : ℝ))^r := by
  have h := mul_le_mul (tuple_norm c (Real.sqrt_nonneg _) hc hx)
    (tuple_norm c (Real.sqrt_nonneg _) hc hy) (norm_nonneg _)
    (pow_nonneg (Real.sqrt_nonneg _) r)
  rwa [← mul_pow, Real.mul_self_sqrt (by positivity)] at h

end ShellAnalysis.Localization
