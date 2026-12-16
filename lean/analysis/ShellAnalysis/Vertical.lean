import ShellAnalysis.Bins
import ShellAnalysis.Scale
import ShellAnalysis.Dyadic

/-!
# Transfer dyadic log-tail bounds to the vertical line in §6

The low-height estimate and the log-tail inputs are explicit hypotheses.
The bound at low heights uses only the length of that segment. Even this
crude factor exp(L^(1/3)) is absorbed into the exponential scale.
-/

noncomputable section
open Set MeasureTheory Filter Real
namespace ShellAnalysis

def height (τ x : ℝ) := √(log x) * (log (log x)) ^ (1+τ)
def shift (τ x : ℝ) := 1/2 + 1 / height τ x
def lowHeight (x : ℝ) := exp (log x ^ (1/3 : ℝ))

theorem scale_mul_height {τ x : ℝ} (hl : 1 < log x) :
    scale τ x * height τ x = log x := by
  have hz := (rpow_pos_of_pos (log_pos hl) (1+τ)).ne'
  rw [scale, height, mul_comm (√(log x)) ((log (log x)) ^ (1+τ)),
    ← mul_assoc, div_mul_cancel₀ _ hz, ← pow_two, sq_sqrt (by linarith)]

theorem shift_power {τ x : ℝ} (hx : 0 < x) (hl : 1 < log x) (hy : 2 < height τ x) :
    x ^ shift τ x = √x * exp (scale τ x) := by
  have h : log x * (1 / height τ x) = scale τ x := by
    rw [mul_one_div, div_eq_iff (show height τ x ≠ 0 by linarith)]
    exact (scale_mul_height hl).symm
  rw [shift, sqrt_eq_rpow, rpow_def_of_pos hx, rpow_def_of_pos hx, mul_add, h, exp_add]

/-- A block has increasing thresholds, top coverage and actual measure bounds.
A is the common upper bound on the log contribution of an individual bin. -/
def TailInput (σ T budget : ℝ) : Prop :=
  ∃ (B rate : ℕ → ℝ) (n : ℕ) (A : ℝ),
    (∀ j < n, B j ≤ B (j+1)) ∧
    (∀ t ∈ Icc T (2*T), zetaLog σ t ≤ B n) ∧
    (∀ j < n, (volume.restrict (Icc T (2*T))).real {t | B j < zetaLog σ t}
        ≤ T * exp (-rate j)) ∧
    B 0 ≤ A ∧ (∀ j < n, B (j+1) - rate j ≤ A) ∧ A + log ((n : ℝ)+1) ≤ budget

def verticalCost (τ x : ℝ) := ∫ t in Icc 0 (x^2), ‖perron x (shift τ x) t‖

theorem low_le (rh : RiemannHypothesis) {x σ T A : ℝ} (hx : 0 < x)
    (hs : 1/2 < σ) (hs' : σ ≠ 1) (hT : 0 < T)
    (hlo : ∀ t ∈ Icc 0 T, invZeta σ t ≤ exp A) :
    (∫ t in Icc 0 T, ‖perron x σ t‖) ≤ T * (x^σ * (exp A * 2)) := by
  have hi := (continuous_perron rh hx hs hs').norm.integrableOn_Icc (a := 0) (b := T)
    (μ := volume)
  calc
    _ ≤ ∫ _t in Icc 0 T, x^σ * (exp A * 2) := by
      refine integral_mono_ae hi (integrableOn_const (measure_Icc_lt_top.ne))
        (ae_restrict_of_forall_mem measurableSet_Icc ?_)
      intro t ht
      have hnorm : 1/2 ≤ ‖vertical σ t‖ := by
        have h := Complex.abs_re_le_norm (vertical σ t)
        rw [vertical_re] at h
        exact hs.le.trans ((le_abs_self _).trans h)
      have hb := inv_anti₀ (by norm_num : (0:ℝ) < 1/2) hnorm
      norm_num at hb
      change ‖perron x σ t‖ ≤ x^σ * (exp A * 2)
      rw [perron, norm_div, norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hx,
        vertical_re, div_eq_mul_inv, mul_inv_rev]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (hlo t ht) hb (by positivity) (exp_pos _).le) (rpow_pos_of_pos hx σ).le
    _ = _ := by
      rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero, max_eq_left hT.le]

/-- Sum the low interval and every remaining dyadic interval.
The factor 1 + 2 log x / log 2 includes the final partial block. -/
theorem line_le (rh : RiemannHypothesis) {x σ T A : ℝ} (hx : 0 < x)
    (hs : 1/2 < σ) (hs' : σ ≠ 1) (ht : 1 ≤ T) (ht' : T ≤ x^2)
    (hlo : ∀ t ∈ Icc 0 T, invZeta σ t ≤ exp A)
    (hblocks : ∀ u ∈ Icc T (x^2), TailInput σ u A) :
    (∫ t in Icc 0 (x^2), ‖perron x σ t‖) ≤
      (2*T + (1 + 2*log x / log 2)) * (x^σ * exp A) := by
  have hT := zero_lt_one.trans_le ht
  have hf := (continuous_perron rh hx hs hs').norm
  have hb : ∀ u ∈ Icc T (x^2), (∫ t in Icc u (2*u), ‖perron x σ t‖) ≤ x^σ * exp A := by
    intro u hu
    obtain ⟨B, rate, n, a, hm, htop, htail, hbase, hstep, ha⟩ := hblocks u hu
    exact (perron_block_le rh hx hs hs' (hT.trans_le hu.1) B rate n a
      hm htop htail hbase hstep).2.trans
      (mul_le_mul_of_nonneg_left (exp_le_exp.mpr ha) (rpow_pos_of_pos hx σ).le)
  have hd := dyadic_le hf (fun _ => norm_nonneg _) hT ht' (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hd
  rw [split_integral hf hT.le ht', add_mul]
  apply add_le_add
  · exact (low_le rh hx hs hs' hT hlo).trans_eq (by ring)
  · exact hd.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ (log_nonneg ht))
        (log_pos (by norm_num : (1:ℝ) < 2)).le) _) (by positivity))

end ShellAnalysis
