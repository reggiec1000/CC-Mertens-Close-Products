import ShellAnalysis.Vertical
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.Tactic.LinearCombination

/-!
# The rectangular Perron shift (§6)

Adapted from haor's work in CGandGameEngineLearner/goldbach-proofs
(commit 26fd7c598), via Visio-Vanitas/neg-moments-grh, commit 02b57c8,
`lean/Conjectures/NegMoments/MertensLiouvilleRhClosure.lean`,
under the Apache License, Version 2.0.

Modified for the present Perron kernel, Mathlib's conjugation theorem,
height x² and a pointwise bound on the horizontal sides. We use the
entire completion of (s-1)ζ(s) so that the kernel is analytic at s = 1.
-/

noncomputable section
namespace ShellAnalysis
open Real Complex Set MeasureTheory
/-- The pole-removed function (s−1)ζ(s) has no zeros to the right of the
critical line under RH, including at s = 1. -/
theorem regular_zeta_ne_zero (rh : RiemannHypothesis) {s : ℂ} (hs : 1/2 < s.re) :
    riemannZeta₁ s ≠ 0 := by
  rcases eq_or_ne s 1 with rfl | h
  · simp
  intro hz
  have hz' : riemannZeta s = 0 := by rw [riemannZeta_eq_inv_sub_mul h, hz, mul_zero]
  have he := rh s hz' (by
    rintro ⟨n, rfl⟩
    simp at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]) h
  linarith

namespace LineShift

private def kernel (x : ℝ) (s : ℂ) := ((x:ℂ)^s * (s-1)) / (riemannZeta₁ s * s)

private theorem kernel_diff (rh : RiemannHypothesis) {x : ℝ} (hx : 0 < x) {s : ℂ}
    (hs : 1/2 < s.re) : DifferentiableAt ℂ (kernel x) s := by
  have hs0 : s ≠ 0 := by rintro rfl; norm_num at hs
  unfold kernel
  exact ((differentiableAt_id.const_cpow (Or.inl (ofReal_ne_zero.mpr hx.ne'))).mul
    (differentiableAt_id.sub_const 1)).div ((differentiable_riemannZeta₁ s).mul
      differentiableAt_id) (mul_ne_zero (regular_zeta_ne_zero rh hs) hs0)

private theorem kernel_eq (x : ℝ) {v t : ℝ} (h : vertical v t ≠ 1) :
    kernel x (vertical v t) = perron x v t := by
  simp only [kernel, perron, div_eq_mul_inv, mul_inv_rev, inv_riemannZeta_eq_sub_mul_of_ne_one h]
  ring

private theorem height_ne_one {v t : ℝ} (ht : t ≠ 0) : vertical v t ≠ 1 := by
  intro h
  exact ht (by simpa using congrArg im h)

private theorem kernel_norm {x v t : ℝ} (hx : 0 < x) (ht : t ≠ 0) :
    ‖kernel x (vertical v t)‖ = x^v * invZeta v t / ‖vertical v t‖ := by
  rw [kernel_eq _ (height_ne_one ht), perron, norm_div, norm_mul,
    norm_cpow_eq_rpow_re_of_pos hx, vertical_re, invZeta]
  simp only [div_eq_mul_inv, mul_inv_rev, mul_assoc]

private theorem kernel_even {x : ℝ} (hx : 0 < x) (v t : ℝ) :
    ‖kernel x (vertical v (-t))‖ = ‖kernel x (vertical v t)‖ := by
  rcases eq_or_ne t 0 with rfl | h
  · simp
  have he : vertical v (-t) = starRingEnd ℂ (vertical v t) := by simp [vertical]
  rw [kernel_norm hx (neg_ne_zero.mpr h), kernel_norm hx h]
  simp only [invZeta, he, riemannZeta_conj, norm_conj]

private theorem horizontal {x d c H : ℝ} (hx : 0 < x) (hd : 1/2 < d)
    (hdc : d ≤ c) (hc : c ≤ 3/2) (hH : 0 < H)
    (hh : ∀ v ∈ Icc d c, x^v * invZeta v H / H ≤ 1)
    (t : ℝ) (ht : t = H ∨ t = -H) :
    ‖∫ v in d..c, kernel x (vertical v t)‖ ≤ 1 := by
  refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) ?_).trans ?_
  · intro v hv
    rw [uIoc_of_le hdc] at hv
    have he : ‖kernel x (vertical v t)‖ = ‖kernel x (vertical v H)‖ := by
      rcases ht with rfl | rfl
      · rfl
      · exact kernel_even hx v H
    rw [he, kernel_norm hx hH.ne']
    refine le_trans ?_ (hh v ⟨hv.1.le, hv.2⟩)
    apply div_le_div_of_nonneg_left (by unfold invZeta; positivity) hH
    simpa only [vertical_im] using Complex.im_le_norm (vertical v H)
  · rw [one_mul, abs_of_nonneg (sub_nonneg.mpr hdc)]
    linarith

private theorem left_side (rh : RiemannHypothesis) {x d H : ℝ} (hx : 0 < x)
    (hd : 1/2 < d) (hd1 : d < 1) (hH : 0 < H) :
    ‖∫ t in -H..H, kernel x (vertical d t)‖ ≤ 2 * ∫ t in Icc 0 H, ‖perron x d t‖ := by
  have he : (fun t => kernel x (vertical d t)) = perron x d :=
    funext fun t => kernel_eq x (vertical_ne_one hd1.ne t)
  rw [he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hH.le]
  have hg := (continuous_perron rh hx hd hd1.ne).norm
  have hs : (∫ t in -H..0, ‖perron x d t‖) = ∫ t in 0..H, ‖perron x d t‖ := by
    have hz := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := H)
      (fun t => ‖perron x d t‖)
    simp only [neg_zero] at hz
    rw [← hz]
    apply intervalIntegral.integral_congr
    intro t _
    rw [← he]
    exact kernel_even hx d t
  apply (intervalIntegral.norm_integral_le_integral_norm (by linarith : -H ≤ H)).trans
  rw [← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable (-H) 0)
    (hg.intervalIntegrable 0 H), hs, two_mul]

private theorem rectangle (rh : RiemannHypothesis) {x d c H : ℝ} (hx : 0 < x)
    (hd : 1/2 < d) (hd1 : d < 1) (hc : 1 < c) (hc' : c ≤ 3/2) (hH : 0 < H)
    (hh : ∀ v ∈ Icc d c, x^v * invZeta v H / H ≤ 1) :
    ‖∫ t in Icc (-H) H, perron x c t‖ ≤ 2 * (1 + ∫ t in Icc 0 H, ‖perron x d t‖) := by
  have hdc := (hd1.trans hc).le
  let f := kernel x
  have eqn := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    (vertical d (-H)) (vertical c H)
    (fun z hz => (kernel_diff rh hx (by
      have hzre := hz.1
      rw [vertical_re, vertical_re, uIcc_of_le hdc] at hzre
      exact hd.trans_le hzre.1)).differentiableWithinAt)
  simp only [vertical_re, vertical_im] at eqn
  let V := fun v : ℝ => ∫ t in -H..H, f (vertical v t)
  let U := fun t : ℝ => ∫ v in d..c, f (vertical v t)
  change U (-H) - U H + I • V c - I • V d = 0 at eqn
  have hv : I • V c = I • V d + U H - U (-H) := by linear_combination eqn
  have h₁ : ‖U H‖ ≤ 1 := horizontal hx hd hdc hc' hH hh H (.inl rfl)
  have h₂ : ‖U (-H)‖ ≤ 1 := horizontal hx hd hdc hc' hH hh (-H) (.inr rfl)
  have h₃ : ‖V d‖ ≤ 2 * ∫ t in Icc 0 H, ‖perron x d t‖ :=
    left_side rh hx hd hd1 hH
  have he : (fun t => kernel x (vertical c t)) = perron x c :=
    funext fun t => kernel_eq x (vertical_ne_one hc.ne' t)
  rw [← he, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -H ≤ H)]
  change ‖V c‖ ≤ _
  calc
    _ = ‖I • V c‖ := by simp
    _ ≤ (‖I • V d‖ + ‖U H‖) + ‖U (-H)‖ := by
      rw [hv]
      exact (norm_sub_le ..).trans (add_le_add_left (norm_add_le ..) _)
    _ ≤ _ := by rw [norm_smul, norm_I, one_mul]; linarith only [h₁, h₂, h₃]

end LineShift

/-- Shift the truncated Perron integral from c to d. The two horizontal
sides cost at most 1 together after normalization by 2π. -/
theorem shift_bound (rh : RiemannHypothesis) {x d c : ℝ} (hx : 1 < x) (hd : 1/2 < d)
    (hd1 : d < 1) (hc : 1 < c) (hc' : c ≤ 3/2)
    (hh : ∀ v ∈ Icc d c, x^v * invZeta v (x^2) / x^2 ≤ 1) :
    ‖(1 / (2 * Real.pi) : ℂ) * ∫ t in Icc (-(x^2)) (x^2), perron x c t‖ ≤
      1 + ∫ t in Icc 0 (x^2), ‖perron x d t‖ := by
  have hx₀ := zero_lt_one.trans hx
  have h := LineShift.rectangle rh hx₀ hd hd1 hc hc' (by positivity) hh
  rw [norm_mul, norm_div, norm_one, norm_mul, Complex.norm_ofNat, Complex.norm_real,
    Real.norm_of_nonneg Real.pi_pos.le, one_div, inv_mul_le_iff₀ (by positivity)]
  exact h.trans (mul_le_mul_of_nonneg_right (by linarith [Real.two_le_pi])
    (by positivity))

end ShellAnalysis
