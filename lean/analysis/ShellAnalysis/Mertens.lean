import ShellAnalysis.Endpoint
import ShellAnalysis.Vertical

/-!
# The final transfer in §6, conditional on the outstanding analytic estimates

The input on the contour already requires truncated Perron, a valid shift
and control of the horizontal sides. It contains no bound on the vertical
integral. The remaining two inputs concern low heights and individual
strict upper tails. No one of these three inputs is established by this file.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace ShellAnalysis

/-- The exact open inputs at a half-integer, using one common enlarged constant. -/
structure Inputs (τ C x : ℝ) : Prop where
  contour : |mertens x| ≤ C + verticalCost τ x
  low : ∀ t ∈ Icc 0 (lowHeight x),
    invZeta (shift τ x) t ≤ exp (C * (log x ^ (1/3 : ℝ) * log (log x)))
  tails : ∀ T ∈ Icc (lowHeight x) (x^2), TailInput (shift τ x) T (C * scale τ x)

/-- Absorb the low segment, the number of blocks, and the bounded error. -/
private theorem absorb {x B T C : ℝ} (hx : 1 ≤ x) (hb : 1 ≤ B)
    (hc : 0 < C) (hl : log x ≤ exp B) (ht : T ≤ exp B) :
    C + (2*T + (1 + 2*log x / log 2)) * (√x * exp B * exp (C*B)) ≤
      (C + (3 + 2 / log 2)) * √x * exp ((2+C) * B) := by
  have htwo := log_pos (by norm_num : (1:ℝ) < 2)
  have hx' : 1 ≤ √x := by simpa using sqrt_le_sqrt hx
  have he : 1 ≤ exp B := one_le_exp_iff.mpr (by linarith)
  have hp : 1 ≤ exp ((2+C)*B) := one_le_exp_iff.mpr (by positivity)
  have hcost : 2*T + (1 + 2*log x / log 2) ≤ (3 + 2 / log 2) * exp B := by
    rw [add_mul, div_mul_eq_mul_div]
    linarith [div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hl
      (by norm_num : (0:ℝ) ≤ 2)) htwo.le]
  rw [add_mul C, add_mul (C * √x)]
  apply add_le_add
  · exact (le_mul_of_one_le_right hc.le hx').trans
      (le_mul_of_one_le_right (by positivity) hp)
  · refine (mul_le_mul_of_nonneg_right hcost (by positivity)).trans_eq ?_
    rw [show (2+C)*B = B + B + C*B by ring, exp_add, exp_add]
    ring

/-- The exponent is exactly sqrt(log x) / (log log x)^(1+τ).
The hypotheses below go beyond RH. In particular the proof of the strict
tail estimates from the prime moments remains separate. -/
theorem mertens_of_inputs (rh : RiemannHypothesis) (τ : ℝ) (hτ : 0 ≤ τ)
    (C : ℝ) (hc : 0 < C)
    (h : ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n : ℝ) + 1/2) → Inputs τ C x) :
    ∃ A K : ℝ, 0 < A ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (A * scale τ x) := by
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  apply of_half_bound τ hτ (2+C) (C + (3 + 2 / log 2)) (by positivity) (by positivity)
  filter_upwards [h, eventually_one_le_scale τ, eventually_loglog_le_scale τ,
    eventually_low_le_scale τ, eventually_two_lt_height τ, eventually_ge_atTop (1:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1,
    (tendsto_log_atTop.comp tendsto_log_atTop).eventually_ge_atTop 1]
    with x hin hb hz hlo hy hx hl hz'
  intro hh
  have hi := hin hh
  have hx' := zero_lt_one.trans_le hx
  change 1 ≤ log (log x) at hz'
  rw [← sqrt_eq_rpow] at hy
  change 2 < height τ x at hy
  have hy' : 0 < height τ x := by linarith
  have hs : 1/2 < shift τ x := by unfold shift; linarith [one_div_pos.mpr hy']
  have hs' : shift τ x ≠ 1 := by
    have : 1 / height τ x < 1/2 := by rw [div_lt_div_iff₀ hy' (by norm_num)]; linarith
    unfold shift
    linarith
  have he : log x ≤ exp (scale τ x) := by
    simpa only [exp_log (show 0 < log x by linarith)] using exp_le_exp.mpr hz
  have hlower : 1 ≤ lowHeight x := one_le_exp_iff.mpr (by positivity)
  have hupper : lowHeight x ≤ exp (scale τ x) :=
    exp_le_exp.mpr ((le_mul_of_one_le_right (by positivity) hz').trans hlo)
  have hx2 : lowHeight x ≤ x^2 := by
    have hlog : scale τ x ≤ log x := calc
      _ ≤ scale τ x * height τ x := le_mul_of_one_le_right (by linarith) (by linarith)
      _ = log x := scale_mul_height hl
    apply hupper.trans
    rw [← exp_log (show 0 < x^2 by positivity), exp_le_exp, log_pow]
    norm_num
    linarith
  have bound := line_le rh hx' hs hs' hlower hx2 (fun t ht' =>
    (hi.low t ht').trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hlo hc.le))) hi.tails
  rw [shift_power hx' hl hy] at bound
  exact hi.contour.trans ((add_le_add le_rfl bound).trans (absorb hx hb hc he hupper))

end ShellAnalysis
