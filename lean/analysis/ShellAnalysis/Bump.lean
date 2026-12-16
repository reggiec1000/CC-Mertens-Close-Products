import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier

/-!
# An integrable nonnegative majorant with bounded Fourier support

Use the squared norm of the Fourier transform of a smooth bump supported
in the unit ball. Plancherel identifies each Fourier coefficient with the
integral of the bump against a translate, which vanishes for disjoint supports.
-/

open MeasureTheory Filter FourierTransform SchwartzMap
open scoped InnerProductSpace Topology Real

namespace ShellAnalysis
noncomputable section

namespace Bump

private def φ : ContDiffBump (0 : ℝ) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

private def g (s : ℝ) : 𝓢(ℝ, ℂ) :=
  ((φ.hasCompactSupport.comp_homeomorph (Homeomorph.addRight s)).comp_left
    (g := Complex.ofReal) Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp
      (φ.contDiff.comp (contDiff_id.add contDiff_const)))

private theorem g_apply (s x : ℝ) : g s x = (φ (x + s) : ℂ) := rfl

private theorem translate (s t : ℝ) :
    𝓕 (g s) t = Complex.exp (((2 * π * s : ℝ) : ℂ) * (t : ℂ) * Complex.I) • 𝓕 (g 0) t := by
  have he : ⇑(g s) = (g 0) ∘ (fun x => x + s) := by
    funext x
    simp [g_apply]
  rw [fourier_coe, fourier_coe, he]
  have h := congrFun (VectorFourier.fourierIntegral_comp_add_right Real.fourierChar volume
    (innerₗ ℝ) (g 0) s) t
  change 𝓕 (⇑(g 0) ∘ (fun x => x + s)) t = Real.fourierChar ⟪s, t⟫_ℝ • 𝓕 ⇑(g 0) t at h
  rw [h, Circle.smul_def, Real.fourierChar_apply, Real.inner_apply]
  congr 3
  push_cast
  ring

private theorem disjoint (s : ℝ) (hs : 2 < |s|) (x : ℝ) :
    ⟪g 0 x, g s x⟫_ℂ = 0 := by
  have hz (y : ℝ) (hy : 1 ≤ |y|) : φ y = 0 :=
    φ.zero_of_le_dist (by simpa [Real.dist_eq, φ] using hy)
  rw [g_apply, g_apply, add_zero]
  rcases le_or_gt 1 |x| with hx | hx
  · simp [hz x hx]
  have hx' : 1 ≤ |x + s| := by
    have := abs_sub (x + s) x
    rw [add_sub_cancel_left] at this
    linarith
  simp [hz (x + s) hx']

private def kernel (t : ℝ) : ℝ := ‖𝓕 (g 0) t‖ ^ 2

private theorem vanish (ω : ℝ) (hω : 4 * π < |ω|) :
    (∫ t : ℝ, (kernel t : ℂ) * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) = 0 := by
  let s := ω / (2 * π)
  have hs : 2 < |s| := by
    rw [show s = ω / (2 * π) from rfl, abs_div, abs_of_pos (show 0 < 2 * π by positivity),
      lt_div_iff₀ (by positivity)]
    linarith
  have hw : 2 * π * s = ω := mul_div_cancel₀ _ (by positivity)
  calc
    _ = ∫ t : ℝ, ⟪𝓕 (g 0) t, 𝓕 (g s) t⟫_ℂ := by
      apply integral_congr_ae
      filter_upwards with t
      rw [translate s t, hw, inner_smul_right, inner_self_eq_norm_sq_to_K, mul_comm]
      simp [kernel]
    _ = ∫ x : ℝ, ⟪g 0 x, g s x⟫_ℂ := integral_inner_fourier_fourier _ _
    _ = 0 := by simp only [disjoint s hs, integral_zero]

private theorem kernel_zero_pos : 0 < kernel 0 := by
  have hφ : φ 0 = 1 := φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)
  have hpos : 0 < ∫ x : ℝ, φ x :=
    φ.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero
      φ.hasCompactSupport φ.nonneg' (show φ 0 ≠ 0 by simp [hφ])
  have hf : 𝓕 (g 0) 0 = Complex.ofReal (∫ x : ℝ, φ x) := by
    rw [fourier_coe, Real.fourier_real_eq_integral_exp_smul]
    simp [g_apply, integral_complex_ofReal]
  unfold kernel
  rw [hf]
  exact pow_pos (norm_pos_iff.mpr (Complex.ofReal_ne_zero.mpr hpos.ne')) _

end Bump

open Bump

/-- A nonnegative integrable majorant near zero with an absolute cutoff
in the angular frequency variable. -/
theorem bump :
    ∃ (K : ℝ → ℝ) (B δ : ℝ), 0 < B ∧ 0 < δ ∧ Continuous K ∧ Integrable K ∧
      (∀ t, 0 ≤ K t) ∧ (∀ t : ℝ, |t| ≤ δ → 1 ≤ K t) ∧
      ∀ ω : ℝ, B < |ω| →
        (∫ t : ℝ, (K t : ℂ) * Complex.exp ((ω : ℂ) * (t : ℂ) * Complex.I)) = 0 := by
  have hcont : Continuous kernel := (𝓕 (g 0)).continuous.norm.pow 2
  have hL := (𝓕 (g 0)).memLp 2 (by norm_num) volume
  have hint : Integrable kernel :=
    (memLp_two_iff_integrable_sq_norm hL.aestronglyMeasurable).mp hL
  let c := kernel 0 / 2
  have hc : 0 < c := half_pos kernel_zero_pos
  have hev : ∀ᶠ x : ℝ in 𝓝 0, c < kernel x :=
    hcont.continuousAt.eventually (lt_mem_nhds (half_lt_self kernel_zero_pos))
  obtain ⟨ε, hε, hnear⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨fun t => kernel t / c, 4 * π, ε / 2, by positivity, half_pos hε,
    hcont.div_const _, hint.div_const _, fun t => div_nonneg (sq_nonneg _) hc.le, ?_, ?_⟩
  · intro t ht
    apply (one_le_div hc).mpr
    apply le_of_lt (hnear ?_)
    rw [Real.dist_eq, sub_zero]
    exact ht.trans_lt (half_lt_self hε)
  · intro ω hω
    simp_rw [Complex.ofReal_div, div_mul_eq_mul_div]
    rw [integral_div, vanish ω hω, zero_div]

end
end ShellAnalysis
