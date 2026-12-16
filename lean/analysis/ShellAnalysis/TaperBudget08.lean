import ShellAnalysis.TaperFormula08
import ShellAnalysis.TaperCost08
import ShellAnalysis.TaperPowers08

/-! # Paper 1, §7. Two uniform error budgets for the gamma taper

The higher powers and the constant from the explicit formula cost o(m).
For the deterministic part we only need a one-sided bound on the
logarithmic factor throughout the dyadic height interval. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

theorem taper_power_budget (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ H : ℝ in atTop, ∀ m α a t : ℝ, 0 < H → 1 ≤ log H →
      H^(1/3:ℝ) ≤ m → 10 ≤ log m → 0 < α → 1 ≤ a → a ≤ H →
      max (log (1/(α*a))) 0 ≤ 2*log H →
      (taperPowers (gammaTaper (log m)) α a t).re + C ≤ ε*m := by
  obtain ⟨K,hK,harm⟩ := prime_harmonic
  have h := (isLittleO_log_rpow_rpow_atTop 2 (show (0:ℝ) < 1/3 by norm_num)).const_mul_left
    (400*K+|C|)
  filter_upwards [h.bound he] with H herr
  intro m α a t hh hj hm hu hα ha ha' hD
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hh _).le] at herr
  have hle := (le_abs_self _).trans herr
  rw [Real.rpow_two] at hle
  have hj₀ := zero_lt_one.trans_le hj
  have hs : (∑ p ∈ primeCutoff a, 1/(p:ℝ)) ≤ K*(2*log H) := by
    exact (harm a ha).trans (mul_le_mul_of_nonneg_left
      (by linarith only [hj,log_le_log (zero_lt_one.trans_le ha) ha']) hK.le)
  have hp := (Complex.re_le_norm _).trans
    ((taper_powers_le (gamma_taper hu) hα ha hj hD t).trans
      (mul_le_mul_of_nonneg_left hs (by positivity)))
  have hc := (le_abs_self C).trans
    (le_mul_of_one_le_right (abs_nonneg C) (one_le_pow₀ hj : (1:ℝ) ≤ (log H)^2))
  linarith only [hp,hc,hle,mul_le_mul_of_nonneg_left hm he.le]

theorem taper_height_cost {H T t m Y ε : ℝ} (ht : 0 < T) (hlog : log T = H)
    (ht' : t ∈ Icc T (2*T)) (ht₀ : 2*π ≤ T) (hh : 0 < H) (hm : 0 < m)
    (hy : 0 < Y) (he : 0 < ε) (hs : (1/Y)*(H/m) ≤ 1/2)
    (hid : log (1/((1/Y)*(H/m))) = log m + log (Y/H))
    (hcost : ∀ α a : ℝ, 0 < α → 0 < a → α*a ≤ (1/Y)*(H/m) →
      log (1/(α*a)) ≤ log (1/((1/Y)*(H/m))) →
      log (1/(1-exp (-(α*a)))) + taperLambda α a * (taperAuto (gammaTaper (log m)) 0-1) ≤
        log (1/(α*a)) + gammaCost + ε) :
    taperCost (gammaTaper (log m)) (1/Y) (H/m) t ≤
      m*(log m + log (Y/H) + gammaCost + ε) := by
  have hlow : 0 ≤ log (t/(2*π)) :=
    log_nonneg ((le_div_iff₀ (by positivity : 0 < 2*π)).mpr (by simpa using ht₀.trans ht'.1))
  have hhi : log (t/(2*π)) ≤ H := by
    rw [← hlog]
    refine log_le_log (div_pos (ht.trans_le ht'.1) (by positivity))
      ((div_le_iff₀ (by positivity)).mpr ?_)
    linarith only [ht'.2,mul_le_mul_of_nonneg_right two_le_pi ht.le,ht]
  have hr : log (t/(2*π))/(H/m) ≤ m := by
    refine (div_le_div_of_nonneg_right hhi (by positivity : 0 ≤ H/m)).trans_eq ?_
    field_simp
  have hpos : 0 ≤ log (1/((1/Y)*(H/m))) := by
    exact log_nonneg ((le_div_iff₀ (by positivity)).mpr (by linarith only [hs]))
  have h := hcost (1/Y) (H/m) (by positivity) (by positivity) le_rfl le_rfl
  rw [← hid]
  exact (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ log (t/(2*π))/(H/m))).trans
    (mul_le_mul_of_nonneg_right hr (by rw [gamma_cost]; positivity))

end ShellAnalysis.V08
