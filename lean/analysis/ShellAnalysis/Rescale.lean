import ShellAnalysis.Expansion
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring

/-!
# Rescaling a Fourier majorant

Dilate the original density by q = R T, where R dominates both the Fourier
cutoff and 2/δ. Then [T, 2T] lies in the plateau and frequencies of absolute
value greater than 1/T lie outside the rescaled Fourier support.
-/

open MeasureTheory Set

namespace ShellAnalysis

private theorem wave_pair_scaled (n m : ℕ) {q : ℝ} (hq : 0 < q) (t : ℝ) :
    wave n t * star (wave m t) =
      Complex.exp ((((Real.log (m : ℝ) - Real.log (n : ℝ)) * q : ℝ) : ℂ) *
        ((t / q : ℝ) : ℂ) * Complex.I) := by
  rw [← Complex.ofReal_mul, mul_assoc _ q (t / q), mul_div_cancel₀ t hq.ne',
    Complex.ofReal_mul, Complex.ofReal_sub]
  simp only [wave, Complex.star_def, ← Complex.exp_conj, map_mul, map_neg,
    Complex.conj_ofReal, Complex.conj_I, ← Complex.exp_add]
  congr 1
  ring

private theorem rescaled_fourier {K : ℝ → ℝ} (hc : Continuous K)
    (hn : ∀ t, 0 ≤ K t) {q : ℝ} (hq : 0 < q) (n m : ℕ) :
    (∫ t, wave n t * star (wave m t) ∂volume.withDensity
      (fun t : ℝ => ENNReal.ofReal (K (t / q)))) =
      |q| • ∫ y : ℝ, (K y : ℂ) *
        Complex.exp ((((Real.log (m : ℝ) - Real.log (n : ℝ)) * q : ℝ) : ℂ) *
          (y : ℂ) * Complex.I) := by
  have hm : Measurable (fun t : ℝ => ENNReal.ofReal (K (t / q))) :=
    (hc.comp (continuous_id.div_const q)).measurable.ennreal_ofReal
  rw [integral_withDensity_eq_integral_toReal_smul hm
    (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← Measure.integral_comp_div]
  apply integral_congr_ae
  filter_upwards with t
  simp only [ENNReal.toReal_ofReal (hn _), Complex.real_smul, wave_pair_scaled n m hq]

/-- One fixed integrable Fourier majorant produces measures for every T > 0
with an absolute mass constant and the exact logarithmic cutoff 1/T. -/
theorem rescale
    (h : ∃ (K : ℝ → ℝ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧ Continuous K ∧ Integrable K ∧
      (∀ t, 0 ≤ K t) ∧ (∀ t : ℝ, |t| ≤ δ → 1 ≤ K t) ∧
      ∀ ω : ℝ, B < |ω| →
        (∫ t : ℝ, (K t : ℂ) * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) = 0) :
    ∃ A : ℝ, 0 < A ∧ ∀ T : ℝ, 0 < T → ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      volume.restrict (Icc T (2*T)) ≤ μ ∧ μ.real univ ≤ A*T ∧
      ∀ n m : ℕ, 1/T < |Real.log (n : ℝ) - Real.log (m : ℝ)| →
        (∫ t, wave n t * star (wave m t) ∂μ) = 0 := by
  obtain ⟨K, B, δ, hB, hδ, hc, hi, hn, plateau, vanish⟩ := h
  let R := max B (2 / δ)
  have hBR : B ≤ R := le_max_left _ _
  have hR : 0 < R := hB.trans_le hBR
  have hδR : 2 ≤ R * δ := (div_le_iff₀ hδ).mp (le_max_right _ _)
  let a := R * ∫ t : ℝ, K t
  have ha : 0 ≤ a := mul_nonneg hR.le (integral_nonneg hn)
  refine ⟨a + 1, add_pos_of_nonneg_of_pos ha zero_lt_one, ?_⟩
  intro T hT
  let q := R * T
  have hq : 0 < q := mul_pos hR hT
  have hk : Integrable (fun t : ℝ => K (t / q)) := hi.comp_div hq.ne'
  refine ⟨volume.withDensity (fun t : ℝ => ENNReal.ofReal (K (t / q))),
    isFiniteMeasure_withDensity_ofReal hk.2, ?_, ?_, ?_⟩
  · rw [← withDensity_indicator_one measurableSet_Icc]
    apply withDensity_mono
    filter_upwards with t
    by_cases ht : t ∈ Icc T (2*T)
    · rw [indicator_of_mem ht, Pi.one_apply, ENNReal.one_le_ofReal]
      apply plateau
      rw [abs_of_pos (div_pos (hT.trans_le ht.1) hq), div_le_iff₀ hq]
      apply ht.2.trans
      rw [show δ * q = R * δ * T by unfold q; ring]
      exact mul_le_mul_of_nonneg_right hδR hT.le
    · rw [indicator_of_notMem ht]
      exact zero_le
  · rw [measureReal_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← integral_eq_lintegral_of_nonneg_ae (f := fun t : ℝ => K (t / q))
        (Filter.Eventually.of_forall fun t => hn (t / q)) hk.1,
      Measure.integral_comp_div, abs_of_pos hq, smul_eq_mul]
    calc
      _ = a * T := by unfold a q; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hT.le
  · intro n m hnm
    have hω : B < |(Real.log (m : ℝ) - Real.log (n : ℝ)) * q| := by
      rw [abs_mul, abs_of_pos hq, abs_sub_comm]
      refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_right hnm hq)
      rw [show 1 / T * q = R by
        unfold q
        rw [mul_comm R T, ← mul_assoc, div_mul_cancel₀ _ hT.ne', one_mul]]
      exact hBR
    rw [rescaled_fourier hc hn hq n m, vanish _ hω, smul_zero]

end ShellAnalysis
