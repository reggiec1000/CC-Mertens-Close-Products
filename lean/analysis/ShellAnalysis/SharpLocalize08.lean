import ShellAnalysis.Dispersion07

/-! # Paper 1, §8.1(ii). Localization of bins with positive cost

The coarse cost uses the positive part of log d + D - cξ. On any
positive superlevel set the clipping is redundant. The same compact
interval can be used for both variables, uniformly over all bins.
-/
namespace ShellAnalysis.V08
open Real

/-- Absorb half the damping into the log coefficient before using the
global cost estimate. This keeps exponential decay in ξ. -/
private theorem upper_xi {c D ε ξ d : ℝ} (hc : 0 < c) (he : 0 < ε)
    (hξ : 0 < ξ) (hd : 0 < d) (h : ε < ξ/d * (log d + D - c*ξ)) :
    ξ ≤ (D - 2 - log (ε*(c/2))) / (c/2) := by
  have hcost := V07.compact_cost (exp_pos (D-c/2*ξ)) (half_pos hc) hξ.le hd
  rw [log_mul (exp_pos _).ne' hd.ne', log_exp,
    show D-c/2*ξ + log d - c/2*ξ = log d + D - c*ξ by ring, ← exp_add] at hcost
  have hb := (lt_div_iff₀ (half_pos hc)).mp (h.trans_le hcost)
  have hl := log_lt_log (mul_pos he (half_pos hc)) hb
  rw [log_exp] at hl
  apply (le_div_iff₀ (half_pos hc)).mpr
  linarith only [hl]

/-- A bin costing more than ε must have both coordinates in one compact
interval depending only on the coarse constants and ε. -/
theorem localize_bins {c D ε : ℝ} (hc : 0 < c) (he : 0 < ε) :
    ∃ l u : ℝ, 0 < l ∧ l ≤ u ∧ ∀ ξ d : ℝ, 0 < ξ → 0 < d →
      ε < ξ/d * (log d + D - c*ξ) → ξ ∈ Set.Icc l u ∧ d ∈ Set.Icc l u := by
  let l := min (ε / exp D) (exp (-D))
  let U := max 1 ((D - 2 - log (ε*(c/2))) / (c/2))
  have hU : 0 < U := zero_lt_one.trans_le (le_max_left _ _)
  let δ := ε/(2*U)
  have hδ : 0 < δ := by unfold δ; positivity
  let V := (D - log δ - 1)/δ
  let u := max l (max U V)
  have hu : U ≤ u := (le_max_left _ _).trans (le_max_right _ _)
  have hv : V ≤ u := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨l,u,by unfold l; positivity, le_max_left _ _,?_⟩
  intro ξ d hξ hd h
  have hx : ξ ≤ U := (upper_xi hc he hξ hd h).trans (le_max_right _ _)
  have hb : ε*d < ξ*(log d + D - c*ξ) := by
    rw [div_mul_eq_mul_div] at h
    exact (lt_div_iff₀ hd).mp h
  have hpos := pos_of_mul_pos_right ((mul_pos he hd).trans hb) hξ.le
  refine ⟨⟨(min_le_left _ _).trans ?_,hx.trans hu⟩, (min_le_right _ _).trans ?_, ?_⟩
  · apply (div_le_iff₀ (exp_pos D)).mpr
    have hl := log_le_sub_one_of_pos (mul_pos hd (exp_pos D))
    rw [log_mul hd.ne' (exp_pos D).ne',log_exp] at hl
    have hh : log d + D - c*ξ ≤ d*exp D := by
      linarith only [hl,mul_pos hc hξ]
    apply le_of_mul_le_mul_right _ hd
    linarith only [hb,mul_le_mul_of_nonneg_left hh hξ.le]
  · apply (le_log_iff_exp_le hd).mp
    linarith only [hpos,mul_pos hc hξ]
  · refine le_trans ?_ hv
    apply (le_div_iff₀ hδ).mpr
    have hl := log_le_sub_one_of_pos (mul_pos hδ hd)
    rw [log_mul hδ.ne' hd.ne'] at hl
    have hh : 2*δ*U = ε := by unfold δ; field_simp
    have hbound : 2*δ*d ≤ log d + D := by
      apply le_of_mul_le_mul_left _ hU
      linarith only [hb,congrArg (· * d) hh,mul_le_mul_of_nonneg_right hx hpos.le,
        mul_pos hU (mul_pos hc hξ)]
    linarith only [hl,hbound]

end ShellAnalysis.V08
