import ShellAnalysis.TaperGamma08

/-! # Paper 1, §8.3. Exact autocorrelation at the edge

For 0 ≤ w ≤ U/2, both factors lie on the positive half of the taper
throughout their overlap. The substitution x = 1/2 − v/U leaves the
convolution of the two gamma profiles, including at w = 0.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

private theorem gamma_near_edge {U v : ℝ} (hu : 0 < U) (hv : 0 ≤ v) (hv' : 2*v ≤ U) :
    gammaTaper U (1/2-v/U) = gammaProfile v / gammaNorm U := by
  have h : v/U ≤ 1/2 := (div_le_iff₀ hu).mpr (by linarith only [hv'])
  rw [gammaTaper,gammaRaw,abs_of_nonneg (sub_nonneg.mpr h),sub_sub_cancel,
    mul_div_cancel₀ _ hu.ne',max_eq_right hv]

theorem taper_edge {U w : ℝ} (hu : 10 ≤ U) (hw : 0 ≤ w) (hw' : 2*w ≤ U) :
    taperAuto (gammaTaper U) (1-w/U) = gammaG w / (U*(gammaNorm U)^2) := by
  have hu₀ : 0 < U := by linarith only [hu]
  let g (x : ℝ) := gammaTaper U x * gammaTaper U (1-w/U-x)
  have hs : Function.support g ⊆ Ioc (1/2-w/U) (1/2) := by
    intro x hx
    constructor
    · by_contra! h
      apply hx
      have h' : 1/2 ≤ |1-w/U-x| := by linarith only [h,le_abs_self (1-w/U-x)]
      unfold g
      rw [(gamma_taper hu).support _ h',mul_zero]
    · by_contra! h
      apply hx
      unfold g
      rw [(gamma_taper hu).support _ (h.le.trans (le_abs_self x)),zero_mul]
  have hsub := intervalIntegral.inv_smul_integral_comp_sub_div (a := 0) (b := w) g U (1/2)
  rw [smul_eq_mul,zero_div,sub_zero] at hsub
  change (∫ x : ℝ, g x) = _
  calc
    _ = ∫ x in (1/2-w/U)..(1/2), g x :=
      (intervalIntegral.integral_eq_integral_of_support_subset hs).symm
    _ = U⁻¹ * ∫ v in (0:ℝ)..w, g (1/2-v/U) := hsub.symm
    _ = U⁻¹ * ∫ v in (0:ℝ)..w,
        (gammaProfile v * gammaProfile (w-v)) / (gammaNorm U)^2 := by
      refine congrArg (U⁻¹ * ·) (intervalIntegral.integral_congr fun v hv => ?_)
      rw [uIcc_of_le hw] at hv
      unfold g
      rw [show 1-w/U-(1/2-v/U) = 1/2-(w-v)/U by ring,
        gamma_near_edge hu₀ hv.1 (by linarith only [hv.2,hw']),
        gamma_near_edge hu₀ (sub_nonneg.mpr hv.2) (by linarith only [hv.1,hw']),
        div_mul_div_comm,sq]
    _ = _ := by
      rw [intervalIntegral.integral_div,gamma_convolution,div_mul_eq_div_div,
        div_eq_inv_mul (gammaG w) U, mul_div_assoc]

/-- Explicit uniform error on the rescaled edge, with no limiting notation. -/
theorem taper_edge_error {U w : ℝ} (hu : 10 ≤ U) (hw : 0 ≤ w) (hw' : 2*w ≤ U) :
    |U*taperAuto (gammaTaper U) (1-w/U)-gammaG w| ≤ 40*w/U := by
  have hu₀ : 0 < U := by linarith only [hu]
  obtain ⟨hn,h₁⟩ := gamma_norm hu
  have hhalf := gamma_norm_half hu
  have hn₀ : 0 < gammaNorm U := by linarith only [hhalf]
  have hsq : 1/4 ≤ (gammaNorm U)^2 := by
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hhalf 2]
  have hgap : 0 ≤ 1-(gammaNorm U)^2 ∧ 1-(gammaNorm U)^2 ≤ 10/U := by
    constructor
    · linarith only [pow_le_pow_left₀ hn₀.le h₁ 2]
    · linarith only [sq_nonneg (1-gammaNorm U),hn,
        show 10/U = 2*(5/U) by ring]
  have hg : 0 ≤ gammaG w ∧ gammaG w ≤ w := by
    rcases hw.eq_or_lt with h|h
    · rw [← h]
      norm_num [gammaG,gammaQuintic]
    · exact ⟨(gamma_convolution_bounds h).1.le,(gamma_convolution_bounds h).2⟩
  rw [taper_edge hu hw hw',← mul_div_assoc,mul_div_mul_left _ _ hu₀.ne',
    div_sub' (pow_ne_zero 2 hn₀.ne'),
    show gammaG w - gammaNorm U ^ 2 * gammaG w = (1 - gammaNorm U ^ 2)*gammaG w by ring,
    abs_of_nonneg (div_nonneg (mul_nonneg hgap.1 hg.1) (sq_nonneg _)),
    div_le_iff₀ (by positivity)]
  calc
    _ ≤ 10/U*w := mul_le_mul hgap.2 hg.2 hg.1 (by positivity)
    _ = 40*w/U*(1/4) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hsq (by positivity)

end ShellAnalysis.V08
