import ShellAnalysis.Mertens
import ShellAnalysis.Tail

/-! The transfer to all real endpoints, with Proposition 4.1 as an explicit input.
There is no appeal to a formalized GRH estimate or contour shift here. -/

open Set Filter Real
namespace ShellAnalysis

/-- Starting from (4.1) with top coverage, the low-height estimate and
the shifted Perron inequality, recover the bound at every large real x.
C and D are independent of x and T. -/
theorem mertens_of_raw_tails (rh : RiemannHypothesis) (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ < 1/4) (C D : ℝ) (hc : 0 < C)
    (hcontour : ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n : ℝ) + 1/2) →
      |mertens x| ≤ C + verticalCost τ x)
    (hlow : ∀ᶠ x : ℝ in atTop, ∀ t ∈ Icc 0 (lowHeight x),
      invZeta (shift τ x) t ≤ exp (C * (log x ^ (1/3 : ℝ) * log (log x))))
    (htails : ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2), RawTail τ D x T) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (A * (√(log x) / (log (log x))^(1+τ))) := by
  let B := max C (binConstant τ D)
  have cb : C ≤ B := le_max_left _ _
  apply mertens_of_inputs rh τ hτ B (hc.trans_le cb)
  filter_upwards [hcontour, hlow, htails, tendsto_log_atTop.eventually_gt_atTop 1,
    eventually_tail_input τ D B hτ hτ'.le (le_max_right _ _)]
    with x hper hlo ht hl hbins
  intro hh
  refine ⟨(hper hh).trans (add_le_add cb le_rfl), ?_, fun T hu => hbins T hu (ht T hu)⟩
  intro t hm
  have hz := log_pos hl
  have hp : 0 < log x := by linarith
  exact (hlo t hm).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right cb (by positivity)))

end ShellAnalysis
