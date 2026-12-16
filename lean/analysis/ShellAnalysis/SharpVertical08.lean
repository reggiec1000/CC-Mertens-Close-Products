import ShellAnalysis.Vertical

/-!
# Vertical transfer from dyadic first moments, Paper 1 §8.2

The mean bound on each high block enters directly, with one factor for
the number of dyadic blocks. The low segment uses a pointwise bound.
-/

noncomputable section
open Set MeasureTheory Real

namespace ShellAnalysis.V08

theorem sharp_line (rh : RiemannHypothesis) {x σ T A : ℝ} (hx : 0 < x)
    (hs : 1/2 < σ) (hs' : σ ≠ 1) (ht : 1 ≤ T) (ht' : T ≤ x^2)
    (hlo : ∀ t ∈ Icc 0 T, invZeta σ t ≤ exp A)
    (hblocks : ∀ u ∈ Icc T (x^2), (∫ t in Icc u (2*u), invZeta σ t) / u ≤ exp A) :
    (∫ t in Icc 0 (x^2), ‖perron x σ t‖) ≤
      (2*T + (1 + 2*log x / log 2)) * (x^σ * exp A) := by
  have hT := zero_lt_one.trans_le ht
  have hf := (continuous_perron rh hx hs hs').norm
  have hz : Continuous (invZeta σ) :=
    (continuous_zeta_vertical hs').norm.inv₀
      (fun t => norm_ne_zero_iff.mpr (zeta_vertical_ne_zero rh hs hs' t))
  have hb : ∀ u ∈ Icc T (x^2), (∫ t in Icc u (2*u), ‖perron x σ t‖) ≤ x^σ * exp A := by
    intro u hu
    have hi : IntegrableOn (invZeta σ) (Icc u (2*u)) := hz.integrableOn_Icc
    calc
      _ ≤ ∫ t in Icc u (2*u), x^σ * (invZeta σ t / u) :=
        integral_mono_ae hf.integrableOn_Icc ((hi.div_const u).const_mul (x^σ))
          (ae_restrict_of_forall_mem measurableSet_Icc
            fun _ ht => perron_pointwise σ hx (hT.trans_le hu.1) ht.1)
      _ = x^σ * ((∫ t in Icc u (2*u), invZeta σ t) / u) := by
        rw [integral_const_mul, integral_div]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hblocks u hu) (rpow_pos_of_pos hx σ).le
  have hd := dyadic_le hf (fun _ => norm_nonneg _) hT ht' (by positivity) hb
  rw [log_pow, Nat.cast_ofNat] at hd
  rw [split_integral hf hT.le ht', add_mul]
  apply add_le_add
  · exact (low_le rh hx hs hs' hT hlo).trans_eq (by ring)
  · exact hd.trans (mul_le_mul_of_nonneg_right
      (add_le_add_right (div_le_div_of_nonneg_right (sub_le_self _ (log_nonneg ht))
        (log_pos (by norm_num : (1:ℝ) < 2)).le) _) (by positivity))

end ShellAnalysis.V08
