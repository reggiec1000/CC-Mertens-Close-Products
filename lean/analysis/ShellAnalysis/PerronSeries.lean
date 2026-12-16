import ShellAnalysis.Bins
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Expanding the truncated Perron integral at c > 1 (§6)

The argument is adapted from TruncatedPerronMobiusR.lean (caciniep,
083a74eed) and MertensLiouvilleRhClosure.lean (haor, 26fd7c598) in
CGandGameEngineLearner/goldbach-proofs, via Visio-Vanitas/neg-moments-grh
(02b57c8), lean/Conjectures/NegMoments, Apache-2.0. See the accompanying
licence and attribution notices.

Here the coefficients are Mathlib's Möbius function. Its absolutely
convergent L-series bounds the integral of norms on every finite segment.
The height and the line of integration can be chosen independently.
-/

noncomputable section
namespace ShellAnalysis
open MeasureTheory Set
open scoped ArithmeticFunction.Moebius LSeries.notation

private def perronTerm (x c : ℝ) (n : ℕ) (t : ℝ) : ℂ :=
  LSeries.term ↗μ (vertical c t) n * ((x:ℂ)^(vertical c t) / vertical c t)

private theorem perronTerm_sum {c : ℝ} (hc : 1 < c) (x t : ℝ) :
    ∑' n, perronTerm x c n t = perron x c t := by
  have hs : 1 < (vertical c t).re := by simpa only [vertical_re] using hc
  have h := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at h
  simp only [perronTerm, tsum_mul_right, perron]
  rw [show (∑' n, LSeries.term ↗μ (vertical c t) n) = (riemannZeta (vertical c t))⁻¹
    from eq_inv_of_mul_eq_one_right h]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

private theorem perronTerm_eq {x : ℝ} (hx : 0 < x) (c : ℝ) (n : ℕ) (t : ℝ) :
    perronTerm x c n t = ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
      (Complex.exp (vertical c t * (Real.log (x / n) : ℂ)) / vertical c t) := by
  rw [perronTerm, LSeries.term_def₀ (by simp)]
  by_cases hn : n = 0
  · simp [hn]
  have hn' : (0:ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr hn),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hx.ne'),
    ← Complex.ofReal_natCast, ← Complex.ofReal_log hn'.le, ← Complex.ofReal_log hx.le,
    Real.log_div hx.ne' hn'.ne', Complex.ofReal_sub, Complex.ofReal_intCast,
    ← mul_div_assoc, mul_assoc, ← Complex.exp_add]
  rw [show (Real.log (n:ℝ):ℂ) * -vertical c t + (Real.log x:ℂ) * vertical c t =
    vertical c t * ((Real.log x:ℂ) - (Real.log (n:ℝ):ℂ)) by ring]
  rw [mul_div_assoc]

private theorem perronTerm_norm {x c : ℝ} (hx : 0 < x) (hc : 1 < c) (n : ℕ) (t : ℝ) :
    ‖perronTerm x c n t‖ ≤ ‖LSeries.term ↗μ (c:ℂ) n‖ * x^c := by
  have hv : 1 ≤ ‖vertical c t‖ := hc.le.trans
    ((vertical_re c t).symm.le.trans (Complex.re_le_norm _))
  rw [perronTerm, norm_mul, norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx,
    LSeries.norm_term_eq, LSeries.norm_term_eq, Complex.ofReal_re, vertical_re]
  exact mul_le_mul_of_nonneg_left (div_le_self (by positivity) hv)
    (by split <;> positivity)

/-- Absolute convergence allows the Möbius series to pass through the integral. -/
theorem hasSum_perron_series {x H c : ℝ} (hx : 0 < x) (hH : 0 < H) (hc : 1 < c) :
    HasSum (fun n : ℕ => ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ t in Icc (-H) H,
        Complex.exp ((c + (t:ℂ)*Complex.I)*(Real.log (x / n):ℂ)) / (c + (t:ℂ)*Complex.I)))
      ((1 / (2 * Real.pi) : ℂ) * (∫ t in Icc (-H) H, perron x c t)) := by
  have hint (n : ℕ) : IntegrableOn (perronTerm x c n) (Icc (-H) H) := by
    have hne (t : ℝ) : vertical c t ≠ 0 := by
      intro h
      have hc0 : c = 0 := by simpa using congrArg Complex.re h
      linarith
    have hcont : Continuous (perronTerm x c n) := by
      simp_rw [show perronTerm x c n = _ from funext (perronTerm_eq hx c n)]
      exact continuous_const.mul ((Complex.continuous_exp.comp
        ((continuous_vertical c).mul continuous_const)).div (continuous_vertical c) hne)
    exact hcont.integrableOn_Icc
  have hs : Summable (fun n => LSeries.term ↗μ (c:ℂ) n) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr (by simpa using hc)
  have hsn : Summable (fun n => ∫ t in Icc (-H) H, ‖perronTerm x c n t‖) := by
    apply ((hs.norm.mul_right (x^c)).mul_right (2*H)).of_norm_bounded
    intro n
    rw [show 2 * H = volume.real (Icc (-H) H) by
      rw [Real.volume_real_Icc_of_le (by linarith : -H ≤ H)]; ring]
    exact norm_setIntegral_le_of_norm_le_const isCompact_Icc.measure_lt_top
      (fun t _ => by rw [Real.norm_of_nonneg (norm_nonneg _)]; exact perronTerm_norm hx hc n t)
  have h := hasSum_integral_of_summable_integral_norm (F := perronTerm x c)
    («μ» := volume.restrict (Icc (-H) H)) hint hsn
  simp_rw [perronTerm_sum hc] at h
  apply (h.mul_left (1 / (2 * Real.pi) : ℂ)).congr_fun
  intro n
  simp_rw [perronTerm_eq hx, MeasureTheory.integral_const_mul]
  exact mul_left_comm _ _ _

theorem perron_series {x H c : ℝ} (hx : 0 < x) (hH : 0 < H) (hc : 1 < c) :
    (1 / (2 * Real.pi) : ℂ) * (∫ t in Icc (-H) H, perron x c t) =
      ∑' n : ℕ, ((ArithmeticFunction.moebius n : ℝ) : ℂ) *
      ((1 / (2 * Real.pi) : ℂ) * ∫ t in Icc (-H) H,
        Complex.exp ((c + (t:ℂ)*Complex.I)*(Real.log (x / n):ℂ)) / (c + (t:ℂ)*Complex.I)) :=
  (hasSum_perron_series hx hH hc).tsum_eq.symm

end ShellAnalysis
