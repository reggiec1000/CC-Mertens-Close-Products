import ShellAnalysis.MajorantZeros08
import ShellAnalysis.MajorantAnchor08
import ShellAnalysis.MajorantEndpoint08
import ShellAnalysis.TheoremTwo08

/-! # Appendix A.1. From the two zero formulas to the Mertens order

The product comparison and the uniform explicit formula are hypotheses.
All Fourier calculations and both upper endpoint estimates are supplied
by the preceding modules. The sharp leading constant is outside this result.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

theorem majorant_cost {α a t : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 0 < a) (ht : 2*π ≤ t) :
    majorantKernel α a 0 / 2 * log (t/(2*π)) - (2-α)/2 * log (t/(2*π)) ≤
      log (t/(2*π)) / a * log (1/(1-exp (-(α*a)))) := by
  have hp : 0 < 2*π := by positivity
  have hl := log_nonneg ((one_le_div hp).mpr ht)
  have he : 0 < 1-exp (-(2*a)) :=
    sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos (by positivity)))
  have hneg := log_nonpos he.le (sub_le_self _ (exp_pos _).le)
  have hrem := mul_nonpos_of_nonneg_of_nonpos (div_nonneg hl ha.le) hneg
  rw [majorantKernel_zero hα hα' ha]
  refine le_trans (le_of_eq ?_) (add_le_of_nonpos_right hrem)
  ring

private theorem off_line_ne_zero (rh : RiemannHypothesis) {α t : ℝ}
    (hα : 0 < α) (ht : 0 < t) : riemannZeta (vertical (1/2+α) t) ≠ 0 := by
  intro hz
  have hn : ¬ ∃ n : ℕ, vertical (1/2+α) t = -2 * (n+1) := by
    rintro ⟨n,h⟩
    have he : 1/2+α = -2*((n:ℝ)+1) := by simpa using congrArg Complex.re h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h1 : vertical (1/2+α) t ≠ 1 := by
    intro h
    exact ht.ne' (by simpa using congrArg Complex.im h)
  have h := rh _ hz hn h1
  rw [vertical_re] at h
  linarith only [h,hα]

/-- The prime-power inequality of Lemma 2.1 with the original ranges,
including shifts for which αa ≥ 1. -/
theorem majorant_of_zero_formulas (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) : ZetaMajorant := by
  obtain ⟨C,t₀,hprod⟩ := hc
  obtain ⟨D,t₁,hweil⟩ := hw (on_line rh) 208 (by norm_num)
  obtain ⟨A,hA⟩ := zeta_anchor
  obtain ⟨B,hB⟩ := majorant_endpoint
  refine ⟨C+D+A+B,max (max t₀ t₁) (2*π),?_⟩
  intro t α a ht hα hα' ha hu hl
  obtain ⟨hh,ht'⟩ := max_le_iff.mp ht
  obtain ⟨hp,hw'⟩ := max_le_iff.mp hh
  have ha₁ : 1 ≤ a := by linarith only [ha,Real.two_le_pi]
  have ha₀ := zero_lt_one.trans_le ha₁
  have ht₀ := lt_of_lt_of_le (by positivity : 0 < 2*π) ht'
  obtain ⟨hs,hh'⟩ := hweil t a hw' ha hu _ (majorant_test hα hα' ha₁ hl)
  have h₂ := (abs_le.mp hh').2
  rw [fourierPrimes_eq hα hα' ha₀,Complex.sub_re] at h₂
  obtain ⟨hsr,h₃⟩ := majorant_zero_sum rh hα hα' ha₀ hs
  have h₁ := (abs_le.mp (hprod t α hp hα hα' (off_line_ne_zero rh hα ht₀) hsr)).2
  have h₄ := majorant_cost hα hα' ha₀ ht'
  have h₅ : -(shiftedPrimes 2 a t).re ≤ B :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hB a t ha₁))
  change zetaLog (1/2+α) t ≤ (shiftedPrimes α a t).re +
    log (t/(2*π)) / a * log (1/(1-exp (-(α*a)))) + (C+D+A+B)
  linarith only [h₁,h₂,h₃,h₄,h₅,hA t]

theorem lemma21_of_zero_formulas (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) : Lemma21 :=
  (majorant_of_zero_formulas rh hc hw).lemma21

theorem mertens_of_zero_formulas (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate)
    (hB : Paper2.Bourgain) (hls : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  mertens_of_external rh (majorant_of_zero_formulas rh hc hw) hB hls

end ShellAnalysis.V08
