import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Growth of the exponential scale in §§5–6

Any fixed power of log log x is absorbed by the gap between two
distinct powers of log x. The low-height exponent uses 1/3 and the
exponential scale uses 1/2. The estimates also cover the replacement
of the Perron endpoint by a half-integer.
-/

open Filter Asymptotics

namespace ShellAnalysis

noncomputable def scale (τ x : ℝ) :=
  Real.sqrt (Real.log x) / (Real.log (Real.log x)) ^ (1 + τ)

theorem eventually_scale_pos (τ : ℝ) :
    ∀ᶠ x : ℝ in atTop, 0 < scale τ x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx
  exact div_pos (Real.sqrt_pos.2 (lt_trans zero_lt_one hx))
    (Real.rpow_pos_of_pos (Real.log_pos hx) _)

/-- The logarithmic gap absorbs arbitrary fixed real powers, also when
the exponent of log log x is negative. -/
theorem isLittleO_logpow_scale (τ b : ℝ) {a : ℝ} (ha : a < 1/2) :
    (fun x : ℝ => Real.log x ^ a * Real.log (Real.log x) ^ b) =o[atTop] scale τ := by
  let f (x : ℝ) := Real.log x ^ a / Real.log (Real.log x) ^ (1+τ)
  have h := (isLittleO_log_rpow_rpow_atTop (b + (1+τ))
    (sub_pos.mpr ha)).comp_tendsto Real.tendsto_log_atTop
  refine (h.mul_isBigO (isBigO_refl f atTop)).congr' ?_ ?_
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx
    have hz := Real.log_pos hx
    have hn := (Real.rpow_pos_of_pos hz (1+τ)).ne'
    simp only [Function.comp_apply, f, Real.rpow_add hz b (1+τ)]
    rw [← mul_div_assoc, mul_right_comm, mul_div_cancel_right₀ _ hn, mul_comm]
  · filter_upwards [Real.tendsto_log_atTop.eventually_gt_atTop 0] with x hx
    simp only [Function.comp_apply, f, scale]
    rw [← mul_div_assoc, ← Real.rpow_add hx, sub_add_cancel, Real.sqrt_eq_rpow]

theorem isLittleO_loglog_scale (τ : ℝ) :
    (fun x : ℝ => Real.log (Real.log x)) =o[atTop] scale τ := by
  simpa only [Real.rpow_zero, Real.rpow_one, one_mul] using
    isLittleO_logpow_scale τ 1 (a := 0) (by norm_num)

theorem isLittleO_low_scale (τ : ℝ) :
    (fun x : ℝ => Real.log x ^ (1/3 : ℝ) * Real.log (Real.log x)) =o[atTop] scale τ := by
  simpa only [Real.rpow_one] using
    isLittleO_logpow_scale τ 1 (a := 1/3) (by norm_num)

theorem eventually_le_scale {f : ℝ → ℝ} {τ : ℝ} (h : f =o[atTop] scale τ) :
    ∀ᶠ x : ℝ in atTop, f x ≤ scale τ x := by
  filter_upwards [h.eventuallyLE, eventually_scale_pos τ] with x hx hp
  rw [Real.norm_eq_abs, Real.norm_of_nonneg hp.le] at hx
  exact (le_abs_self _).trans hx

theorem eventually_loglog_le_scale (τ : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log (Real.log x) ≤ scale τ x :=
  eventually_le_scale (isLittleO_loglog_scale τ)

theorem eventually_low_le_scale (τ : ℝ) :
    ∀ᶠ x : ℝ in atTop, Real.log x ^ (1/3 : ℝ) * Real.log (Real.log x) ≤ scale τ x :=
  eventually_le_scale (isLittleO_low_scale τ)

theorem tendsto_scale_atTop (τ : ℝ) : Tendsto (scale τ) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have h : (fun _ : ℝ => b) =o[atTop] scale τ := by
    simpa only [Real.rpow_zero, mul_one] using
      (isLittleO_logpow_scale τ 0 (a := 0) (by norm_num)).const_mul_left b
  exact eventually_le_scale h

theorem eventually_one_le_scale (τ : ℝ) :
    ∀ᶠ x : ℝ in atTop, 1 ≤ scale τ x :=
  (tendsto_scale_atTop τ).eventually_ge_atTop 1

theorem eventually_two_lt_height (τ : ℝ) :
    ∀ᶠ x : ℝ in atTop,
      2 < Real.log x ^ (1/2 : ℝ) * Real.log (Real.log x) ^ (1 + τ) := by
  filter_upwards [(tendsto_scale_atTop (-2-τ)).eventually_gt_atTop 2,
    Real.tendsto_log_atTop.eventually_gt_atTop 1] with x hx hl
  rwa [scale, Real.sqrt_eq_rpow, show 1 + (-2-τ) = -(1+τ) by ring,
    Real.rpow_neg (Real.log_pos hl).le, div_inv_eq_mul] at hx

private theorem half_log {x y : ℝ} (hx : 0 < x) (hlarge : 2 * Real.log 2 ≤ Real.log x)
    (h : x/2 ≤ y) : Real.log x / 2 ≤ Real.log y := by
  have hlog := Real.log_le_log (half_pos hx) h
  rw [Real.log_div hx.ne' (by norm_num)] at hlog
  linarith

/-- Comparing with any endpoint within a factor of two controls the scale
uniformly, including for the half-integer used in Perron's formula. -/
theorem eventually_near_scale (τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ᶠ x : ℝ in atTop, ∀ y : ℝ, x/2 ≤ y → y ≤ 2*x →
      scale τ y ≤ (2 * 2 ^ (1+τ)) * scale τ x := by
  have ht : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (2 * Real.log 2),
    ht.eventually_ge_atTop (2 * Real.log 2)] with x hx hl hz
  intro y hlo hhi
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hl0 : 0 < Real.log x := Real.log_pos hx
  have hz0 : 0 < Real.log (Real.log x) :=
    lt_of_lt_of_le (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hz
  have hlow := half_log hl0 hz (half_log hx0 hl hlo)
  have hu := Real.log_le_log (lt_of_lt_of_le (half_pos hx0) hlo) hhi
  rw [Real.log_mul (by norm_num) hx0.ne'] at hu
  have hroot : Real.sqrt (Real.log y) ≤ 2 * Real.sqrt (Real.log x) := by
    rw [Real.sqrt_le_iff, mul_pow, Real.sq_sqrt hl0.le]
    exact ⟨by positivity, by linarith⟩
  unfold scale
  calc
    _ ≤ (2 * Real.sqrt (Real.log x)) / (Real.log (Real.log x) / 2) ^ (1+τ) :=
      div_le_div₀ (by positivity) hroot (Real.rpow_pos_of_pos (half_pos hz0) _)
        (Real.rpow_le_rpow (half_pos hz0).le hlow (by positivity))
    _ = _ := by
      rw [Real.div_rpow hz0.le (by norm_num), div_div_eq_mul_div]
      ring

theorem eventually_half_scale (τ : ℝ) (hτ : 0 ≤ τ) :
    ∀ᶠ x : ℝ in atTop, scale τ ((⌊x⌋₊ : ℝ) + 1/2) ≤ (2 * 2 ^ (1+τ)) * scale τ x := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_near_scale τ hτ] with x hx h
  apply h
  · linarith [Nat.lt_floor_add_one x]
  · linarith [Nat.floor_le (show 0 ≤ x by linarith)]

end ShellAnalysis
