import ShellAnalysis.SharpLocalize08

/-! # Paper 1, §8.1(ii). Localization with capped damping -/

namespace ShellAnalysis.V08
open Real Filter

/-- On the capped branch the cost is uniformly small for ξ ≤ 2J,
regardless of the size of d. -/
private theorem cap_bound {J ξ d : ℝ} (D : ℝ) (hJ : 0 < J)
    (hξ : 0 < ξ) (hx : ξ ≤ 2*J) (hd : 0 < d) :
    ξ/d * (log d + D - 2*log J) ≤ 2 * exp (D-1) / J := by
  have ht := log_le_sub_one_of_pos (div_pos (mul_pos hd (exp_pos (D-1))) (pow_pos hJ 2))
  rw [log_div (mul_pos hd (exp_pos _)).ne' (pow_pos hJ 2).ne',
    log_mul hd.ne' (exp_pos _).ne', log_exp, log_pow, Nat.cast_ofNat] at ht
  calc
    _ ≤ ξ/d * (d * exp (D-1) / J^2) :=
      mul_le_mul_of_nonneg_left (by linarith only [ht]) (div_pos hξ hd).le
    _ = ξ * (exp (D-1) / J^2) := by field_simp
    _ ≤ 2*J * (exp (D-1) / J^2) := mul_le_mul_of_nonneg_right hx (by positivity)
    _ = _ := by field_simp

/-- The uncapped compact interval still works for all sufficiently large J. -/
theorem capped_localize {c D ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ᶠ J : ℝ in atTop,
      ∀ ξ d : ℝ, 0 < ξ → ξ ≤ 2*J → 0 < d →
      ε < ξ/d * (log d + D - min (2*log J) (c*ξ)) →
      ξ ∈ Set.Icc l u ∧ d ∈ Set.Icc l u := by
  obtain ⟨l,u,hl,hu,hs⟩ := localize_bins (D := D) hc he
  refine ⟨l,u,hl,hu,?_⟩
  filter_upwards [eventually_ge_atTop (2 * exp (D-1) / ε)] with J h
  have hJ : 0 < J := lt_of_lt_of_le (by positivity) h
  intro ξ d hξ hx hd hb
  rcases le_total (2*log J) (c*ξ) with hcap | hcap
  · rw [min_eq_left hcap] at hb
    have hsmall : 2 * exp (D-1) / J ≤ ε := by
      rw [div_le_iff₀ hJ, mul_comm ε]
      exact (div_le_iff₀ he).mp h
    exact (hb.not_ge ((cap_bound D hJ hξ hx hd).trans hsmall)).elim
  · rw [min_eq_right hcap] at hb
    exact hs ξ d hξ hd hb

end ShellAnalysis.V08
