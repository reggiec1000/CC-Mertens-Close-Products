import Mathlib.NumberTheory.Chebyshev

/-!
# Reciprocal prime mass in logarithmic strips

Chebyshev's upper bound on θ controls the sum of reciprocals in each
unit strip. Grouping by the integer part of a − log p keeps the number
of strips at most 1 + (a − b), including both endpoints.
-/

noncomputable section
namespace ShellAnalysis
open Real

private theorem unit_strip_mass (a x : ℝ) (ha : 0 < a) (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ a / 2 ≤ log (p : ℝ) ∧
      x - 1 ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ x) :
    ∑ p ∈ s, 1 / (p : ℝ) ≤ 2 * exp 1 * log 4 / a := by
  have sub : s ⊆ Nat.primesLE ⌊exp x⌋₊ := by
    intro p hp
    obtain ⟨hp', _, _, h⟩ := hs p hp
    exact Nat.mem_primesLE.mpr ⟨Nat.le_floor ((log_le_iff_le_exp
      (Nat.cast_pos.mpr hp'.pos)).mp h), hp'⟩
  apply le_of_mul_le_mul_left _ (show 0 < a / 2 * exp (x - 1) by positivity)
  calc
    _ ≤ ∑ p ∈ s, log (p : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro p hp
      obtain ⟨hp', ha', hx, _⟩ := hs p hp
      have hpos : 0 < (p : ℝ) := Nat.cast_pos.mpr hp'.pos
      rw [mul_one_div, div_le_iff₀ hpos]
      exact mul_le_mul ha' ((le_log_iff_exp_le hpos).mp hx)
        (exp_pos _).le (ha'.trans' (by positivity))
    _ ≤ Chebyshev.theta (exp x) := by
      rw [Chebyshev.theta_eq_sum_primesLE]
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro p hp _
      exact log_nonneg (Nat.one_le_cast.mpr (Nat.prime_of_mem_primesLE hp).one_le)
    _ ≤ log 4 * exp x := Chebyshev.theta_le_log4_mul_x (exp_pos _).le
    _ = _ := by rw [exp_sub]; field_simp

theorem strip_mass_bound (a b : ℝ) (ha : 10 ≤ a) (hb : a / 2 ≤ b) (hba : b ≤ a)
    (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ b ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ a) :
    ∑ p ∈ s, 1 / (p : ℝ) ≤ 2 * exp 1 * log 4 * (1 + (a - b)) / a := by
  let f (p : ℕ) := ⌊a - log (p : ℝ)⌋₊
  let I := Finset.range (⌊a - b⌋₊ + 1)
  have maps : ∀ p ∈ s, f p ∈ I := by
    intro p hp
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le
      (Nat.floor_mono (sub_le_sub_left (hs p hp).2.1 a)))
  have ha' : 0 < a := by linarith
  calc
    _ = ∑ j ∈ I, ∑ p ∈ s with f p = j, 1 / (p : ℝ) :=
      (Finset.sum_fiberwise_of_maps_to maps _).symm
    _ ≤ ∑ _j ∈ I, 2 * exp 1 * log 4 / a := by
      apply Finset.sum_le_sum
      intro j _
      apply unit_strip_mass a (a - j) ha'
      intro p hp
      obtain ⟨hp₀, rfl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp', hb', hu⟩ := hs p hp₀
      refine ⟨hp', hb.trans hb', ?_, ?_⟩
      · unfold f
        linarith [Nat.lt_floor_add_one (a - log (p : ℝ))]
      · unfold f
        linarith [Nat.floor_le (sub_nonneg.mpr hu)]
    _ = ((⌊a - b⌋₊ : ℝ) + 1) * (2 * exp 1 * log 4 / a) := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_succ]
    _ ≤ ((a - b) + 1) * (2 * exp 1 * log 4 / a) := by
      exact mul_le_mul_of_nonneg_right (add_le_add_left (Nat.floor_le (sub_nonneg.mpr hba)) _)
        (by have : 0 < log 4 := log_pos (by norm_num); positivity)
    _ = _ := by ring

theorem strip_mass :
    ∃ C : ℝ, 0 < C ∧ ∀ (a b : ℝ), 10 ≤ a → a / 2 ≤ b → b ≤ a → ∀ s : Finset ℕ,
    (∀ p ∈ s, p.Prime ∧ b ≤ log (p : ℝ) ∧ log (p : ℝ) ≤ a) →
      ∑ p ∈ s, 1 / (p : ℝ) ≤ C * (1 + (a - b)) / a := by
  have : 0 < log 4 := log_pos (by norm_num)
  exact ⟨_, by positivity, strip_mass_bound⟩

end ShellAnalysis
