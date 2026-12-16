import ShellAnalysis.SharpTail08

/-! # Paper 1, §6. Comparison of the weighted band variances

On each interval of width at most ρ, freezing the exponential weight at
the left endpoint costs at most exp ρ. The intervals need only be disjoint.
-/

noncomputable section
namespace ShellAnalysis.V08
open Real Set Filter MeasureTheory

/-- Unweighted variance on one open band in the edge variable. -/
def gammaBand (a b : ℝ) := 4 * ∫ w : ℝ in Ioo a b, (gammaG w)^2

private theorem gammaSquare_continuous : Continuous (fun w => (gammaG w)^2) := by
  unfold gammaG gammaQuintic
  fun_prop

theorem gammaBand_pos {a b : ℝ} (ha : 0 ≤ a) (hb : a < b) : 0 < gammaBand a b := by
  unfold gammaBand
  apply mul_pos (by norm_num)
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hb.le]
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (gammaSquare_continuous.intervalIntegrable _ _) _ hb
  intro w hw
  exact pow_pos (gamma_convolution_bounds (ha.trans_lt hw.1)).1 2

theorem gammaBand_sum {n : ℕ} {a b : Fin n → ℝ} {ρ : ℝ} (ha : ∀ i, 0 ≤ a i)
    (hd : Pairwise (fun i j => Disjoint (Ioo (a i) (b i)) (Ioo (a j) (b j))))
    (hw : ∀ i, b i - a i ≤ ρ) :
    (∑ i, exp (-a i) * gammaBand (a i) (b i)) ≤ exp ρ * gammaVariance := by
  let f := fun w : ℝ => exp (-w) * (gammaG w)^2
  let s := fun i => Ioo (a i) (b i)
  have hf : IntegrableOn f (Ioi 0) volume := by
    by_contra h
    have he : (∫ w in Ioi 0, f w) = 0 := integral_undef h
    have hγ := gamma_variance
    change 4 * (∫ w in Ioi 0, f w) = 407/2916 at hγ
    rw [he] at hγ
    norm_num at hγ
  have hs (i : Fin n) : s i ⊆ Ioi 0 := fun _ h => (ha i).trans_lt h.1
  have hi (i : Fin n) : IntegrableOn f (s i) volume := hf.mono_set (hs i)
  have hsum : (∑ i, ∫ w in s i, f w) ≤ ∫ w in Ioi 0, f w := by
    rw [← integral_iUnion_fintype (s := s) (fun _ => measurableSet_Ioo) hd hi]
    refine setIntegral_mono_set hf (Eventually.of_forall fun w => ?_)
      (Eventually.of_forall fun _ h => iUnion_subset hs h)
    exact mul_nonneg (exp_pos _).le (sq_nonneg _)
  calc
    _ ≤ ∑ i, exp ρ * 4 * ∫ w in s i, f w := by
      apply Finset.sum_le_sum
      intro i _
      have hg : IntegrableOn (fun w => (gammaG w)^2) (s i) volume :=
        gammaSquare_continuous.integrableOn_Icc.mono_set Ioo_subset_Icc_self
      rw [gammaBand, ← mul_assoc, ← integral_const_mul, ← integral_const_mul]
      refine setIntegral_mono_on (Integrable.const_mul hg _) (Integrable.const_mul (hi i) _)
        measurableSet_Ioo ?_
      intro w h
      have hwe : exp (-a i) ≤ exp ρ * exp (-w) := by
        rw [← exp_add, exp_le_exp]
        linarith only [hw i,h.2]
      unfold f
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hwe (by norm_num : (0:ℝ) ≤ 4))
        (sq_nonneg (gammaG w))).trans_eq (by ring)
    _ ≤ exp ρ * gammaVariance := by
      rw [← Finset.mul_sum, gammaVariance, ← mul_assoc]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

end ShellAnalysis.V08
