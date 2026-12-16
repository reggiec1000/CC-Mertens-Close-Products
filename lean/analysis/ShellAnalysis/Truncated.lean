import ShellAnalysis.PerronSeries
import ShellAnalysis.PerronError
import ShellAnalysis.Endpoint

/-! Truncated Perron for the actual Möbius function, with a uniform
absolute error at half-integers. This proof needs no zero hypothesis. -/
noncomputable section
namespace ShellAnalysis
open Real Set
namespace Truncation

private def cutoff (x : ℝ) (n : ℕ) : ℂ :=
  ((ArithmeticFunction.moebius n : ℝ) : ℂ) * if 0 < log (x/n) then 1 else 0

private theorem side {x : ℝ} (hx : 1 < x) (hh : ∃ j : ℕ, x = (j:ℝ)+1/2)
    {n : ℕ} (hn : 0 < n) :
    log (x/n) ≠ 0 ∧ (0 < log (x/n) ↔ n ≤ ⌊x⌋₊) := by
  have hn' : 0 < (n:ℝ) := Nat.cast_pos.mpr hn
  have hx' := zero_lt_one.trans hx
  have hne : (n:ℝ) ≠ x := by
    intro e
    have := half_gap hh n
    rw [e, sub_self, abs_zero] at this
    linarith
  rw [Nat.le_floor_iff hx'.le]
  rcases lt_or_gt_of_ne hne with h|h
  · have h' := log_pos ((one_lt_div hn').mpr h)
    exact ⟨h'.ne', iff_of_true h' h.le⟩
  have h' := log_neg (div_pos hx' hn') ((div_lt_one hn').mpr h)
  exact ⟨h'.ne, iff_of_false h'.not_gt h.not_ge⟩

private theorem hasSum_cutoff {x : ℝ} (hx : 1 < x) (hh : ∃ j : ℕ, x = (j:ℝ)+1/2) :
    HasSum (cutoff x) (mertens x : ℂ) := by
  have eq : (mertens x : ℂ) = ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, cutoff x n := by
    rw [mertens, Complex.ofReal_sum]
    apply Finset.sum_congr rfl
    intro n hn
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hn
    simp [cutoff, (side hx hh hl).2.mpr hu]
  rw [eq]
  apply hasSum_sum_of_ne_finset_zero
  intro n hn
  by_cases h : n = 0
  · simp [cutoff, h]
  have hp := Nat.pos_of_ne_zero h
  have hu : ¬ n ≤ ⌊x⌋₊ := fun hu => hn (Finset.mem_Icc.mpr ⟨hp, hu⟩)
  simp [cutoff, (side hx hh hp).2, hu]

/-- At height x² a fixed right line and an integrable error majorant
suffice. The constant is independent of the half-integer x. -/
theorem truncated : ∃ B : ℝ, ∀ x : ℝ, 1 < x → (∃ j : ℕ, x = (j:ℝ)+1/2) →
    ‖(mertens x : ℂ) - (1 / (2 * Real.pi) : ℂ) *
      ∫ t in Icc (-(x^2)) (x^2), perron x right t‖ ≤ B := by
  refine ⟨(∑' n : ℕ, 20 * (n:ℝ)^(-right)) + 480, ?_⟩
  intro x hx hh
  have hx' := zero_lt_one.trans hx
  have hc : 1 < right := by norm_num [right]
  have hser := hasSum_perron_series hx' (sq_pos_of_pos hx') hc
  obtain ⟨B, hB, hb⟩ := sum_major hx
  apply le_trans _ hb
  apply ((hasSum_cutoff hx hh).sub hser).norm_le_of_bounded hB
  intro n
  simp only [cutoff, ← mul_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  by_cases h : n = 0
  · subst n
    simpa using major_nonneg hx 0
  have hp := Nat.pos_of_ne_zero h
  have hμ : |(ArithmeticFunction.moebius n : ℝ)| ≤ 1 := by
    exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := n))
  refine (mul_le_of_le_one_left (norm_nonneg _) hμ).trans ?_
  exact (perron_kernel (zero_lt_one.trans hc) (sq_pos_of_pos hx') (side hx hh hp).1).trans
    (error_major hx hh hp)

end Truncation
end ShellAnalysis
