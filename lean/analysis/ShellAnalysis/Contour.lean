import ShellAnalysis.OrdinaryEndpoint
import ShellAnalysis.Horizontal
import ShellAnalysis.LineShift
import ShellAnalysis.Truncated
import ShellAnalysis.ZetaDisk
import ShellAnalysis.ZetaLower
import ShellAnalysis.LowParameters

/-!
# The contour estimates of §6, including the ordinary endpoint

The proofs use a fixed right line and a local Poisson–Jensen argument.
The low-height estimate only uses RH. The horizontal bound also uses
the majorant at the same cutoff as in the manuscript.
-/
noncomputable section
namespace ShellAnalysis
open Filter Real Set

private theorem shift_bounds {τ x : ℝ} (hy : 2 < height τ x) :
    1/2 < shift τ x ∧ shift τ x < 1 := by
  have hy' : 0 < height τ x := by linarith
  have h : 1 / height τ x < 1/2 := by
    rw [div_lt_div_iff₀ hy' (by norm_num)]
    linarith
  unfold shift
  constructor <;> linarith [one_div_pos.mpr hy']

theorem low_height_of_rh (rh : RiemannHypothesis) (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) :
    LowHeightBound τ := by
  obtain ⟨C, hC, hz⟩ := zeta_disk_bounds
  obtain ⟨D, hD⟩ := low_parameters hC τ ht ht'
  refine ⟨D, ?_⟩
  filter_upwards [hD] with x hx
  intro t h
  obtain ⟨hy, hscale⟩ := hx t h
  obtain ⟨hs, hs'⟩ := shift_bounds hy
  have hz' := inverse_log_bound rh hC hy (hz t).1 (hz t).2
  have he : exp (zetaLog (shift τ x) t) = invZeta (shift τ x) t := by
    rw [zetaLog, exp_neg, exp_log (norm_pos_iff.mpr (zeta_vertical_ne_zero rh hs hs'.ne t)),
      invZeta]
  rw [← he]
  exact exp_le_exp.mpr (hz'.trans hscale)

theorem shifted_contour (rh : RiemannHypothesis) (h21 : Lemma21)
    (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) : ShiftedContour τ := by
  obtain ⟨B, hB⟩ := Truncation.truncated
  refine ⟨B+1, ?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ), eventually_two_lt_height τ,
    eventual_horizontal h21 τ ht ht'] with x hx hy hh
  intro hhalf
  have hy' : 2 < height τ x := by rwa [height, sqrt_eq_rpow]
  obtain ⟨hd, hd'⟩ := shift_bounds hy'
  have he := shift_bound rh hx hd hd' (by norm_num : (1:ℝ)<21/20) (by norm_num) hh
  have hb := hB x hx hhalf
  rw [← Real.norm_eq_abs, ← Complex.norm_real, add_assoc, verticalCost]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add hb he)

end ShellAnalysis
