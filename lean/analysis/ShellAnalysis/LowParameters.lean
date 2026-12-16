import ShellAnalysis.Vertical

/-!
# Scale comparison for the low part of the contour (§6)

For t up to exp((log x)^(1/3)), the local Jensen estimate has cost
O((log x)^(1/3) log log x), including the pole-removal factor.
-/

noncomputable section
namespace ShellAnalysis
open Filter Real Set

private theorem low_cost {C Y Z W t : ℝ} (hC : 1 ≤ C) (hY : 2 < Y)
    (hZ : 1 ≤ Z) (hW : 1 ≤ W) (hl : log Y ≤ 2*Z) (ht : |t| ≤ exp W) :
    log (2+|t|) + (25 + log (4*Y) / log (14/13)) * log (C^2 * (2+|t|)^2) ≤
      (3 + (25 + 5/log (14/13)) * (2*log C + 6)) * (W * Z) := by
  have hden : 0 < log (14/13) := Real.log_pos (by norm_num)
  have hc := Real.log_nonneg hC
  have hc' := zero_lt_one.trans_le hC
  have hY' : 0 < Y := by linarith
  have h₁ : log (2+|t|) ≤ 3*W := by
    have hu : 2+|t| ≤ 3*exp W := by linarith [Real.add_one_le_exp W]
    apply (Real.log_le_log (by positivity) hu).trans
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_exp]
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 3 by norm_num)]
  have h₂ : log (4*Y) ≤ 5*Z := by
    rw [Real.log_mul (by positivity) hY'.ne']
    linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 4 by norm_num)]
  have h₃ : log (C^2 * (2+|t|)^2) ≤ (2*log C + 6)*W := by
    rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
      Nat.cast_ofNat]
    linarith [mul_le_mul_of_nonneg_left hW hc]
  have h₄ : 25 + log (4*Y) / log (14/13) ≤ (25 + 5/log (14/13))*Z := by
    rw [add_mul, div_mul_eq_mul_div]
    linarith [div_le_div_of_nonneg_right h₂ hden.le]
  have h₅ : 0 ≤ log (C^2 * (2+|t|)^2) := by
    apply Real.log_nonneg
    exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ hC)
      (one_le_pow₀ (by linarith [abs_nonneg t]))
  have h₆ : W ≤ W * Z := le_mul_of_one_le_right (by linarith) hZ
  have hz := zero_lt_one.trans_le hZ
  linarith only [h₁, h₆, mul_le_mul h₄ h₃ h₅ (by positivity)]

theorem low_parameters {C : ℝ} (hC : 1 ≤ C) (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) :
    ∃ D : ℝ, ∀ᶠ x : ℝ in atTop, ∀ t ∈ Set.Icc 0 (lowHeight x),
      let Y := height τ x
      2 < Y ∧ Real.log (2+|t|) + (25 + Real.log (4*Y) / Real.log (14/13)) *
        Real.log (C^2 * (2+|t|)^2) ≤ D * (Real.log x ^ (1/3 : ℝ) * Real.log (Real.log x)) := by
  refine ⟨3 + (25 + 5/log (14/13)) * (2*log C + 6), ?_⟩
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [tendsto_log_atTop.eventually_ge_atTop 1, hz.eventually_ge_atTop 1,
    eventually_two_lt_height τ] with x hL hZ hY
  intro t h
  have hl := zero_lt_one.trans_le hL
  have hZ' := zero_lt_one.trans_le hZ
  have hY' : 2 < height τ x := by rwa [height, Real.sqrt_eq_rpow]
  have hW := Real.one_le_rpow hL (show (0:ℝ) ≤ 1/3 by norm_num)
  have hy : Real.log (height τ x) ≤ 2 * log (log x) := by
    rw [height, Real.log_mul (by positivity) (by positivity), Real.log_sqrt hl.le,
      Real.log_rpow hZ']
    have h₁ := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hZ')
      (show 0 ≤ 1 + τ by positivity)
    have h₂ := mul_le_mul_of_nonneg_right ht' hZ'.le
    linarith
  exact ⟨hY', low_cost hC hY' hZ hW hy (by rw [abs_of_nonneg h.1]; exact h.2)⟩

end ShellAnalysis
