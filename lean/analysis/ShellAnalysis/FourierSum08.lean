import ShellAnalysis.Short

/-!
# Fourier localization for arbitrary coefficients on a finite set

The expansion is indexed by pairs of integers. Coefficients may already
include all their multiplicities. Compact Fourier support removes precisely
the terms outside the logarithmic window, with no length hypothesis.
-/
noncomputable section
namespace ShellAnalysis.V08
open MeasureTheory Set Filter

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {A T : ℝ}

private def pairTerm (f : ℕ → ℂ) (p : ℕ × ℕ) (t : ℝ) : ℂ :=
  (f p.1 * star (f p.2)) * (wave p.1 t * star (wave p.2 t))

private theorem pair_norm (f : ℕ → ℂ) (p : ℕ × ℕ) (t : ℝ) :
    ‖pairTerm f p t‖ = ‖f p.1‖ * ‖f p.2‖ := by
  simp only [pairTerm, norm_mul, norm_star, norm_wave, mul_one]

private theorem pair_integrable (f : ℕ → ℂ) (p : ℕ × ℕ) :
    Integrable (pairTerm f p) μ := by
  have hc : Continuous (pairTerm f p) := by unfold pairTerm wave; fun_prop
  exact (integrable_const _).mono' hc.aestronglyMeasurable
    (Eventually.of_forall fun t => (pair_norm f p t).le)

private theorem pair_expansion (s : Finset ℕ) (f : ℕ → ℂ) (t : ℝ) :
    (↑(‖∑ n ∈ s, f n * wave n t‖ ^ 2) : ℂ) = ∑ p ∈ s ×ˢ s, pairTerm f p t := by
  rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.sum_product]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [pairTerm, Complex.star_def, map_mul]
  exact mul_mul_mul_comm _ _ _ _

private theorem localized_expansion (s : Finset ℕ) (f : ℕ → ℂ) (h : Majorant μ A T) :
    (∫ t in Icc T (2*T), ‖∑ n ∈ s, f n * wave n t‖ ^ 2) ≤
      ‖∑ p ∈ s ×ˢ s, ∫ t, pairTerm f p t ∂μ‖ := by
  have hi := integrable_finsetSum (μ := μ) (f := pairTerm f) (s ×ˢ s)
    (fun p _ => pair_integrable f p)
  have he : (fun t => ∑ p ∈ s ×ˢ s, pairTerm f p t) =
      (fun t => (↑(‖∑ n ∈ s, f n * wave n t‖ ^ 2) : ℂ)) :=
    funext fun t => (pair_expansion s f t).symm
  rw [he] at hi
  have hf := hi.norm
  simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)] at hf
  rw [← integral_finsetSum _ (fun p _ => pair_integrable f p), he,
    integral_complex_ofReal, Complex.norm_real, Real.norm_eq_abs]
  exact (integral_mono_measure h.dominates
    (Eventually.of_forall fun _ => sq_nonneg _) hf).trans (le_abs_self _)

/-- An arbitrary Dirichlet polynomial costs only the absolute products
of its coefficients over the close ordered pairs, including the diagonal. -/
theorem localized_sum (s : Finset ℕ) (f : ℕ → ℂ) (ht : 0 < T) (h : Majorant μ A T) :
    (∫ t in Icc T (2*T), ‖∑ n ∈ s, f n * wave n t‖ ^ 2) / T ≤
      A * ∑ n ∈ s, ∑ m ∈ s,
        if |Real.log (n:ℝ) - Real.log (m:ℝ)| ≤ 1/T then ‖f n‖ * ‖f m‖ else 0 := by
  rw [div_le_iff₀ ht]
  refine (localized_expansion s f h).trans ((norm_sum_le _ _).trans ?_)
  rw [Finset.sum_product, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun n _ => ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_le_sum fun m _ => ?_
  split
  · rw [mul_comm A, mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left h.mass (by positivity))
    apply norm_integral_le_of_norm_le_const
    exact Eventually.of_forall fun t => (pair_norm f (n,m) t).le
  · next hfar =>
      simp only [pairTerm, integral_const_mul, h.support n m (lt_of_not_ge hfar),
        mul_zero, norm_zero, zero_mul, le_refl]

end ShellAnalysis.V08
