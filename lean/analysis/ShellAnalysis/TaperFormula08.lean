import ShellAnalysis.TaperTests08
import ShellAnalysis.TaperTail08
import ShellAnalysis.TaperPrimes08
import ShellAnalysis.TaperZeros08
import ShellAnalysis.MajorantTransfer08

/-! # Paper 1, §7. A tapered prime-power majorant from the two zero formulas

We use the same two explicit hypotheses as in Appendix A.1. The flat
test is subtracted, so it needs the lower side of the explicit formula.
The additive constant is uniform over the entire class of tapers. -/
noncomputable section
namespace ShellAnalysis.V08
open Real

def taperCost (f : ℝ → ℝ) (α a t : ℝ) : ℝ :=
  log (t/(2*π))/a * (log (1/(1-exp (-(α*a)))) + taperLambda α a * (taperAuto f 0-1))

def TaperMajorant : Prop :=
  ∃ C t₀ : ℝ, ∀ t α a : ℝ, t₀ ≤ t → 0 < α → α*a ≤ 1/2 →
    2*π ≤ a → a ≤ (log t)^(2/3:ℝ) → log (1/α) ≤ 10*a →
    ∀ f : ℝ → ℝ, IsTaper f →
      zetaLog (1/2+α) t ≤
        (primePoly a (taperPrime f α a) t + taperPowers f α a t).re + taperCost f α a t + C

theorem taper_cost_le {t α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 0 < a) (ht : 2*π ≤ t) (f : ℝ → ℝ) :
    majorantKernel α a 0 / 2 * log (t/(2*π)) - (2-α)/2 * log (t/(2*π)) +
      (taperSpectrum f a (taperLambda α a) 0 / 2 * log (t/(2*π)) -
        flatSpectrum a (taperLambda α a) 0 / 2 * log (t/(2*π))) ≤ taperCost f α a t := by
  refine (add_le_add (majorant_cost hα hα' ha ht) le_rfl).trans_eq ?_
  simp only [taperCost,taperSpectrum,flatSpectrum,zero_div,sub_zero,mul_one]
  ring

theorem taper_majorant (rh : RiemannHypothesis) (hc : CompletedComparison)
    (hw : WeilEstimate) : TaperMajorant := by
  obtain ⟨C,t₀,hprod⟩ := hc
  obtain ⟨D,t₁,hweil⟩ := hw (on_line rh) 208 (by norm_num)
  obtain ⟨E,t₂,hcorr⟩ := hw (on_line rh) 2000 (by norm_num)
  obtain ⟨A,hA⟩ := zeta_anchor
  obtain ⟨B,hB⟩ := majorant_endpoint
  refine ⟨C+D+2*E+A+B,max (max t₀ t₁) (max t₂ (2*π)),?_⟩
  intro t α a ht hα hs ha hu hl f hf
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp ht
  obtain ⟨hp,hw'⟩ := max_le_iff.mp h₀
  obtain ⟨he,ht'⟩ := max_le_iff.mp h₁
  have ha₁ : 1 ≤ a := by linarith only [ha,two_le_pi]
  have ha₀ := zero_lt_one.trans_le ha₁
  have ha₂ : 2 ≤ a := by linarith only [ha,two_le_pi]
  have hα' : α ≤ 1/4 := by linarith only [hs,mul_le_mul_of_nonneg_left ha₂ hα.le]
  have hα₁ : α ≤ 1 := by linarith only [hα']
  have hn := zeta_vertical_ne_zero rh (show 1/2 < 1/2+α by linarith only [hα])
    (by linarith only [hα']) t
  have hL := taperLambda_nonneg α a
  have hL' := taperLambda_le hα ha₁ hl
  obtain ⟨hsm,hm⟩ := hweil t a hw' ha hu _ (majorant_test hα hα₁ ha₁ hl)
  obtain ⟨hsf,hfl⟩ := hcorr t a he ha hu _ (flat_test ha₁ hL hL')
  obtain ⟨hst,hta⟩ := hcorr t a he ha hu _
    (taper_test hf (fun _ h => hf.cos_tail h) ha₁ hL hL')
  obtain ⟨hsr,hsum⟩ := taper_zero_sum rh hf hα hα₁ ha₁ hsm hsf hst
  have hcmp := (abs_le.mp (hprod t α hp hα hα₁ hn hsr)).2
  have hm' := (abs_le.mp hm).2
  rw [fourierPrimes_eq hα hα₁ ha₀,Complex.sub_re] at hm'
  have hb : -(shiftedPrimes 2 a t).re ≤ B :=
    (neg_le_abs _).trans ((Complex.abs_re_le_norm _).trans (hB a t ha₁))
  rw [← taper_primes,Complex.sub_re,Complex.add_re]
  linarith only [hcmp,hsum,hm',(abs_le.mp hfl).1,(abs_le.mp hta).2,
    taper_cost_le hα hα₁ ha₀ ht' f,hb,hA t]

end ShellAnalysis.V08
