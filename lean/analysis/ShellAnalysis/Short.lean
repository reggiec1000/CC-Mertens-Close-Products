import ShellAnalysis.Fourier
import ShellAnalysis.ShortCoeffs
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# The short prime-polynomial moment

For distinct positive integers at most T, the log-frequency gap is strictly
larger than 1/T, even when the upper integer equals T. Integrating the
expanded polynomial against the majorant therefore gives an exact diagonal.
-/

noncomputable section
open MeasureTheory Set Filter

namespace ShellAnalysis

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A T : ℝ}

private theorem directed_gap {n m : ℕ} (hn : 0 < n) (hnm : n < m) (hm : (m : ℝ) ≤ T) :
    1 / T < Real.log (m : ℝ) - Real.log (n : ℝ) := by
  have hn' : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hnm' : (n : ℝ) < m := Nat.cast_lt.mpr hnm
  have hm' := hn'.trans hnm'
  have hr := Real.log_lt_sub_one_of_pos (div_pos hn' hm')
    ((div_lt_one hm').mpr hnm').ne
  rw [Real.log_div hn'.ne' hm'.ne', div_sub_one hm'.ne'] at hr
  have hgap : (n : ℝ) + 1 ≤ m := by exact_mod_cast Nat.succ_le_of_lt hnm
  calc
    1 / T ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm' hm
    _ ≤ ((m : ℝ) - n) / m := div_le_div_of_nonneg_right (by linarith) hm'.le
    _ < _ := by rw [← neg_sub (n : ℝ) m, neg_div]; linarith

theorem short_gap {n m : ℕ} (hn : 0 < n ∧ (n : ℝ) ≤ T)
    (hm : 0 < m ∧ (m : ℝ) ≤ T) (hne : n ≠ m) :
    1 / T < |Real.log (n : ℝ) - Real.log (m : ℝ)| := by
  rcases lt_or_gt_of_ne hne with h | h
  · rw [abs_sub_comm]
    exact (directed_gap hn.1 h hm.2).trans_le (le_abs_self _)
  · exact (directed_gap hm.1 h hn.2).trans_le (le_abs_self _)

private def crossTerm (f : ℕ → ℂ) (n m : ℕ) (t : ℝ) : ℂ :=
  (f n * star (f m)) * (wave n t * star (wave m t))

private theorem int_crossTerm (f : ℕ → ℂ) (n m : ℕ) :
    Integrable (crossTerm f n m) μ := by
  have hc : Continuous (crossTerm f n m) := by unfold crossTerm wave; fun_prop
  apply (integrable_const (‖f n‖ * ‖f m‖)).mono' hc.aestronglyMeasurable
  exact Eventually.of_forall fun t => by simp [crossTerm, norm_wave]

private theorem short_expand (s : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    (↑(‖∑ n ∈ s, f n * wave n t‖ ^ 2) : ℂ) =
      ∑ n ∈ s, ∑ m ∈ s, crossTerm f n m t := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro n _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m _
  rw [crossTerm, Complex.star_def, map_mul]
  exact mul_mul_mul_comm _ _ _ _

/-- An exact diagonal identity for an arbitrary supported Dirichlet polynomial. -/
theorem short_diagonal (s : Finset ℕ) (f : ℕ → ℂ)
    (hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ T) (h : Majorant μ A T) :
    (∫ t, ‖∑ n ∈ s, f n * wave n t‖ ^ 2 ∂μ) =
      μ.real univ * ∑ n ∈ s, ‖f n‖ ^ 2 := by
  have hi (n : ℕ) : Integrable (fun t => ∑ m ∈ s, crossTerm f n m t) μ :=
    integrable_finsetSum s (fun m _ => int_crossTerm f n m)
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum]
  simp_rw [short_expand]
  rw [integral_finsetSum s (fun n _ => hi n)]
  apply Finset.sum_congr rfl
  intro n hn
  rw [integral_finsetSum s (fun m _ => int_crossTerm f n m),
    Finset.sum_eq_single_of_mem n hn]
  · have diag (t : ℝ) : crossTerm f n n t = (↑(‖f n‖ ^ 2) : ℂ) := by
      simp only [crossTerm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_wave, one_pow, Complex.ofReal_one, mul_one]
    simp_rw [diag]
    rw [integral_const, Complex.real_smul]
  · intro m hm hmn
    have hz := h.support n m (short_gap (hs n hn) (hs m hm) hmn.symm)
    simp only [crossTerm, integral_const_mul, hz, mul_zero]

private theorem int_short_sq (s : Finset ℕ) (f : ℕ → ℂ) :
    Integrable (fun t => ‖∑ n ∈ s, f n * wave n t‖ ^ 2) μ := by
  have hc : Continuous (fun t => ‖∑ n ∈ s, f n * wave n t‖ ^ 2) := by
    unfold wave
    fun_prop
  apply (integrable_const ((∑ n ∈ s, ‖f n‖) ^ 2)).mono' hc.aestronglyMeasurable
  filter_upwards with t
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact (norm_sum_le _ _).trans_eq (by simp [norm_wave])

/-- A short prime moment for any finite prime list with distinct entries.
The length condition is imposed on the actual product of each ordered tuple. -/
theorem short_moment (ps : List ℕ) (r : ℕ) (c : ℕ → ℂ)
    (nd : ps.Nodup) (hp : ∀ p ∈ ps, Shell.Factors.IsPrime p)
    (hA : 0 < A) (ht : 0 < T)
    (length : ∀ xs ∈ Shell.Coefficients.tuples ps r, (xs.prod : ℝ) ≤ T)
    (h : Majorant μ A T) :
    (∫ t in Icc T (2*T), ‖shortPoly ps c t‖ ^ (2*r)) / T ≤
      A * (r.factorial : ℝ) * (∑ p ∈ ps.toFinset, ‖c p‖ ^ 2) ^ r := by
  let s := (Shell.Power.support ps r).toFinset
  let f := Shell.Coefficients.coeff ps r c
  have hs : ∀ n ∈ s, 0 < n ∧ (n : ℝ) ≤ T := by
    intro n hn
    obtain ⟨xs, hxs, rfl⟩ := Shell.Power.support_iff.mp (List.mem_toFinset.mp hn)
    refine ⟨List.prod_pos ?_, length xs hxs⟩
    intro p hmem
    exact Nat.zero_lt_one.trans (hp p ((Shell.Coefficients.mem_tuples.mp hxs).2 p hmem)).1
  have he (t : ℝ) : ‖shortPoly ps c t‖ ^ (2*r) = ‖∑ n ∈ s, f n * wave n t‖ ^ 2 := by
    rw [Nat.mul_comm 2 r, pow_mul, ← norm_pow, short_power ps r c t nd hp]
  simp_rw [he]
  rw [div_le_iff₀ ht]
  refine (integral_mono_measure h.dominates (Eventually.of_forall fun _ => sq_nonneg _)
    (int_short_sq s f)).trans ?_
  rw [short_diagonal s f hs h]
  calc
    _ ≤ (A*T) * ((r.factorial : ℝ) * (∑ p ∈ ps.toFinset, ‖c p‖ ^ 2) ^ r) :=
      mul_le_mul h.mass (short_squares ps r c nd hp)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _) (mul_pos hA ht).le
    _ = _ := by ring

end ShellAnalysis
