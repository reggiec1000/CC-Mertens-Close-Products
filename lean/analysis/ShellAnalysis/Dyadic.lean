import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! Cover a finite segment by doubling intervals. The last interval may overshoot.
No hypothesis is made on blocks starting beyond the original segment. -/

open MeasureTheory Set Filter
namespace ShellAnalysis

theorem split_integral {a b c : ℝ} {f : ℝ → ℝ} (hf : Continuous f)
    (hab : a ≤ b) (hbc : b ≤ c) :
    (∫ t in Icc a c, f t) = (∫ t in Icc a b, f t) + ∫ t in Icc b c, f t := by
  rw [integral_Icc_eq_integral_Ioc, integral_Icc_eq_integral_Ioc,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab,
    ← intervalIntegral.integral_of_le hbc, ← intervalIntegral.integral_of_le (hab.trans hbc),
    intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable _ _)
      (hf.intervalIntegrable _ _)]

/-- From a uniform integral bound A, with the exact logarithmic cost of the cover. -/
theorem dyadic_le {T X A : ℝ} {f : ℝ → ℝ} (hf : Continuous f) (hn : ∀ t, 0 ≤ f t)
    (hT : 0 < T) (hX : T ≤ X) (ha : 0 ≤ A)
    (hb : ∀ u ∈ Icc T X, (∫ t in Icc u (2*u), f t) ≤ A) :
    (∫ t in Icc T X, f t) ≤ (1 + (Real.log X - Real.log T) / Real.log 2) * A := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨n, hn'⟩ := pow_unbounded_of_one_lt (X/T) (show (1 : ℝ) < 2 by norm_num)
  have hc := (div_lt_iff₀ hT).mp hn'
  clear hn'
  induction n generalizing T with
  | zero => rw [pow_zero, one_mul] at hc; exact (hc.not_ge hX).elim
  | succ n ih =>
    have hfirst := hb T ⟨le_rfl, hX⟩
    by_cases hx : X ≤ 2*T
    · have hsub : Icc T X ⊆ Icc T (2*T) := Icc_subset_Icc_right hx
      calc
        _ ≤ ∫ t in Icc T (2*T), f t :=
          setIntegral_mono_set hf.integrableOn_Icc (Eventually.of_forall hn)
            (Eventually.of_forall hsub)
        _ ≤ A := hfirst
        _ ≤ _ := le_mul_of_one_le_left ha (le_add_of_nonneg_right
          (div_nonneg (sub_nonneg.mpr (Real.log_le_log hT hX)) hl.le))
    · have hu := (not_le.mp hx).le
      have ht : T ≤ 2*T := by linarith
      have hrem : X < 2^n * (2*T) := by rwa [pow_succ, mul_assoc] at hc
      have hsecond := ih (show 0 < 2*T by positivity) hu
        (fun u a => hb u ⟨ht.trans a.1, a.2⟩) hrem
      rw [split_integral hf ht hu]
      refine (add_le_add hfirst hsecond).trans_eq ?_
      rw [Real.log_mul (by norm_num) hT.ne']
      field_simp
      ring

end ShellAnalysis
