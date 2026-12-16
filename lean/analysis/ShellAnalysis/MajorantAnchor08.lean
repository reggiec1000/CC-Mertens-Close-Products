import ShellAnalysis.Bins
import Mathlib.NumberTheory.LSeries.Dirichlet

/-! # Paper 1, Appendix A.1. The upper comparison point

The L-series of the Möbius function is absolutely convergent to 1/ζ on
each vertical line to the right of 1. Its absolute sum depends only on
the real part, and therefore controls the negative logarithm uniformly.
-/
namespace ShellAnalysis.V08
open scoped LSeries.notation

theorem zeta_anchor_of_one_lt {σ : ℝ} (hσ : 1 < σ) :
    ∃ C : ℝ, ∀ t : ℝ, zetaLog σ t ≤ C := by
  let f := ↗ArithmeticFunction.moebius
  refine ⟨Real.log (∑' n, ‖LSeries.term f (σ:ℂ) n‖), ?_⟩
  intro t
  have hs : 1 < (vertical σ t).re := by rwa [vertical_re]
  have hid := ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  rw [ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs] at hid
  have hrec : LSeries f (vertical σ t) = (riemannZeta (vertical σ t))⁻¹ :=
    eq_inv_of_mul_eq_one_right hid
  have hn : LSeries f (vertical σ t) ≠ 0 := right_ne_zero_of_mul_eq_one hid
  have hsum : Summable (LSeries.term f (vertical σ t)) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  rw [zetaLog, ← Real.log_inv, ← norm_inv, ← hrec]
  apply Real.log_le_log (norm_pos_iff.mpr hn)
  refine (norm_tsum_le_tsum_norm hsum.norm).trans_eq (tsum_congr ?_)
  intro n
  rw [LSeries.norm_term_eq, LSeries.norm_term_eq, vertical_re, Complex.ofReal_re]

/-- Displacement 2 from the critical line gives real part 5/2. -/
theorem zeta_anchor : ∃ C : ℝ, ∀ t : ℝ, zetaLog (5/2) t ≤ C :=
  zeta_anchor_of_one_lt (by norm_num)

end ShellAnalysis.V08
