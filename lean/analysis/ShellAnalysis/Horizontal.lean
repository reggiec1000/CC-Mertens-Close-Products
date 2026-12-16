import ShellAnalysis.Majorant

/-!
# The horizontal segments in §6

Use Lemma 2.1 at height T = x² and cutoff log X = (3/2) log log T.
For every horizontal shift, log (1/α) is at most 0.52 log log T.
We allow 0.37 log T for the deterministic term and 0.05 log T each
for the prime sum and the remaining terms. This suffices even with the
fixed initial Perron abscissa 21/20.
-/

noncomputable section
namespace ShellAnalysis
open Filter Real Set

theorem FormulaBlock.horizontal {C K t₀ Y T : ℝ} (h : FormulaBlock C K t₀ Y T)
    (hJ : 100 ≤ log (log T)) (hY : log Y ≤ 0.52 * log (log T)) :
    zetaLog (1/2 + 1/Y) T ≤ 0.47 * log T := by
  let H := log T
  let a := 3/2 * log H
  have hh : 1 ≤ H := h.size.large
  have hj : 100 ≤ log H := hJ
  have hj' : 0 < log H := by linarith
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' := zero_lt_one.trans_le ha
  have hh' := zero_lt_one.trans_le hh
  have hy := zero_lt_one.trans_le h.shift
  obtain ⟨_, hb, hp⟩ := h.cutoff (a := a) (t := T)
    ⟨le_rfl, by linarith [h.tpos]⟩
    (show log H / 2 ≤ a by unfold a; linarith) h.size.cutoff
  have hl : max (log (Y/a)) 0 ≤ 0.52 * log H :=
    max_le ((Real.log_le_log (by positivity) (div_le_self hy.le ha)).trans hY) (by positivity)
  have hd : H/a * (1 + max (log (Y/a)) 0) ≤ 0.37 * H := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl)
      (show 0 ≤ H/a by positivity)).trans ?_
    unfold a
    field_simp
    linarith
  have hv : H^(1/4 : ℝ) ≤ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh (show (1/4:ℝ) ≤ 1 by norm_num)
  rw [← mul_div_assoc, h.size.top_power] at hp
  refine hb.trans ?_
  change _ + H/a * (1 + max (log (Y/a)) 0) + H^(1/4:ℝ)/20 ≤ 0.47*H
  change ‖primePoly a (explicitPrime (1/Y) a) T‖ ≤ H/20 at hp
  linarith

private theorem log_height_horizontal (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, log (height τ x) ≤ 0.52 * log (log (x^2)) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have hratio : ∀ᶠ Z : ℝ in atTop, 100*log Z ≤ Z := by
    have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1:ℝ) by norm_num)).const_mul_left 100
    filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop (0:ℝ)] with Z hZ hp
    simp only [Real.rpow_one, Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at hZ
    exact (le_abs_self _).trans hZ
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hz.eventually_gt_atTop 0,
    hz.eventually hratio] with x hL hZ hr
  have hterm := mul_le_mul_of_nonneg_left hr (show 0 ≤ 1+τ by positivity)
  have hterm' := mul_le_mul_of_nonneg_right ht' hZ.le
  have hj : log (log x) ≤ log (log (x^2)) := by
    apply Real.log_le_log hL
    rw [Real.log_pow, Nat.cast_ofNat]
    linarith
  rw [height, Real.log_mul (by positivity) (by positivity), Real.log_sqrt hL.le,
    Real.log_rpow hZ]
  linarith

private theorem horizontal_of_log {x v : ℝ} (hx : 1 < x) (hv : v ≤ 21/20)
    (hz : zetaLog v (x^2) ≤ 0.47 * log (x^2)) :
    x^v * invZeta v (x^2) / x^2 ≤ 1 := by
  have hx' := zero_lt_one.trans hx
  have hz' : invZeta v (x^2) ≤ exp (zetaLog v (x^2)) := by
    unfold invZeta zetaLog
    by_cases he : riemannZeta (vertical v (x^2)) = 0
    · simp [he]
    · rw [Real.exp_neg, Real.exp_log (norm_pos_iff.mpr he)]
  rw [div_le_one (by positivity)]
  refine (mul_le_mul_of_nonneg_left hz' (Real.rpow_pos_of_pos hx' v).le).trans ?_
  rw [Real.rpow_def_of_pos hx', ← Real.exp_add, ← Real.le_log_iff_exp_le (by positivity),
    Real.log_pow, Nat.cast_ofNat]
  rw [Real.log_pow, Nat.cast_ofNat] at hz
  have hl := Real.log_pos hx
  linarith [mul_le_mul_of_nonneg_left hv hl.le]

theorem eventual_horizontal (h : Lemma21) (τ : ℝ) (ht : 0 ≤ τ) (ht' : τ ≤ 1/2) :
    ∀ᶠ x : ℝ in atTop, ∀ v ∈ Set.Icc (shift τ x) (21/20),
      x^v * invZeta v (x^2) / x^2 ≤ 1 := by
  obtain ⟨C, t₀, hc, hf⟩ := h
  obtain ⟨K, hk, hm⟩ := prime_harmonic
  have htend : Tendsto (fun x : ℝ => x^2) atTop atTop :=
    tendsto_pow_atTop (by norm_num : 2 ≠ 0)
  have hH := tendsto_log_atTop.comp htend
  have hJ := tendsto_log_atTop.comp hH
  filter_upwards [eventually_gt_atTop (1:ℝ), htend.eventually_ge_atTop t₀,
    hJ.eventually_ge_atTop 100, hH.eventually (eventually_majorant_size C K),
    eventually_two_lt_height τ, log_height_horizontal τ ht ht'] with x hx ht₀ hj hs hy hlog
  intro v hv
  have hx' := zero_lt_one.trans hx
  have hY : 0 < height τ x := by
    rw [height, Real.sqrt_eq_rpow]
    linarith
  let α := v - 1/2
  have hα : 1 / height τ x ≤ α := by
    unfold α
    linarith [show 1/2 + 1 / height τ x ≤ v from hv.1]
  have hα' : 0 < α := (one_div_pos.mpr hY).trans_le hα
  have hα₁ : α ≤ 1 := by unfold α; linarith [hv.2]
  have hα₂ : 1 ≤ 1/α := (le_div_iff₀ hα').mpr (by linarith)
  have hupper : 1/α ≤ height τ x := by
    rw [div_le_iff₀ hα']
    linarith [(div_le_iff₀ hY).mp hα]
  have hlog' := (Real.log_le_log (one_div_pos.mpr hα') hupper).trans hlog
  change 100 ≤ log (log (x^2)) at hj
  have block : FormulaBlock C K t₀ (1/α) (x^2) :=
    ⟨hc, hk, hf, hm, by positivity, ht₀, hα₂, by linarith, hs⟩
  have hz := block.horizontal hj hlog'
  rw [show 1/(1/α) = α by field_simp, show 1/2+α = v by unfold α; ring] at hz
  exact horizontal_of_log hx hv.2 hz

end ShellAnalysis
