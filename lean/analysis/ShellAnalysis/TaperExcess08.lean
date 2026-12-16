import ShellAnalysis.TaperExPoint08

/-! # Paper 1, Appendix A.2. The envelope away from the origin

Integrate the lower bound from α to 1/a. The remainder is nonnegative.
The resulting multiplier is log(1/(αa)) − 2 + 2αa. We may drop its last
term and take the positive part, which still costs only a bounded amount
relative to the leading logarithm for αa ≤ 1. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

private theorem taper_integral {α a : ℝ} (hα : 0 < α) (ha : 0 < a)
    (hc : α ≤ 1/a) :
    IntervalIntegrable (fun u => u⁻¹-2*a) volume α (1/a) ∧
    log (1/(α*a))-2 ≤ ∫ u in α..(1/a), u⁻¹-2*a := by
  have hi : IntervalIntegrable (fun u => u⁻¹-2*a) volume α (1/a) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hc
    have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Icc α (1/a)) :=
      continuousOn_id.inv₀ fun _ hu => (hα.trans_le hu.1).ne'
    exact hinv.sub continuousOn_const
  have hd (u : ℝ) (hu : u ∈ uIcc α (1/a)) :
      HasDerivAt (fun x => log x - 2*a*x) (u⁻¹-2*a) u := by
    rw [uIcc_of_le hc] at hu
    have hmul := (hasDerivAt_id' u).const_mul (2*a)
    rw [mul_one] at hmul
    exact (hasDerivAt_log (hα.trans_le hu.1).ne').sub hmul
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi,
    one_div,log_inv,log_mul hα.ne' ha.ne',one_div,log_inv,
    mul_assoc (2:ℝ) a a⁻¹,mul_inv_cancel₀ ha.ne']
  linarith only [mul_pos ha hα]

/-- The ordinary majorant pays for the full subtraction of the flat
squared sinc outside the central interval |za| ≤ 1. -/
theorem taper_excess {α a z : ℝ} (hα : 0 < α) (hα' : α ≤ 1)
    (ha : 1 ≤ a) (hz : 1 ≤ |z*a|) :
    log ((4+z^2)/(α^2+z^2)) + 2*taperLambda α a * (2*sin (z*a/2)/(z*a))^2 ≤
      majorantReal α a z := by
  have ha₀ := zero_lt_one.trans_le ha
  have h₂ : α ≤ 2 := by linarith only [hα']
  rcases le_or_gt (log (1/(α*a))-2) 0 with h|h
  · rw [taperLambda,max_eq_left h,mul_zero,zero_mul,add_zero]
    exact majorantReal_ge hα hα' ha₀ z
  have hc : α ≤ 1/a := by
    apply (le_div_iff₀ ha₀).mpr
    by_contra! hgt
    have hl := log_nonpos (by positivity : 0 ≤ 1/(α*a))
      ((div_le_one (mul_pos hα ha₀)).mpr hgt.le)
    linarith only [h,hl]
  have hd : 1/a ≤ 2 := (div_le_self zero_le_one ha).trans (by norm_num)
  have hb : IntervalIntegrable (fun u => 2*u/(u^2+z^2)) volume α 2 := by
    apply ContinuousOn.intervalIntegrable_of_Icc h₂
    have h₁ : Continuous (fun u : ℝ => 2*u) := by fun_prop
    have hd' : Continuous (fun u : ℝ => u^2+z^2) := by fun_prop
    refine h₁.continuousOn.div hd'.continuousOn ?_
    intro u hu
    have hu₀ := hα.trans_le hu.1
    exact (by positivity : 0 < u^2+z^2).ne'
  have hi := majorantReal_integrable hα h₂ ha₀ z
  have hf : IntervalIntegrable (taperDiff a z) volume α 2 := hi.sub hb
  have hf' : IntervalIntegrable (taperDiff a z) volume α (1/a) := hf.mono_set (by
    rw [uIcc_of_le hc,uIcc_of_le h₂]
    exact Icc_subset_Icc le_rfl hd)
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc α 2)] taperDiff a z := by
    refine (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all volume ?_)
    intro u hu
    exact taperDiff_nonneg (hα.trans hu.1) ha₀ z
  obtain ⟨hg,hg'⟩ := taper_integral hα ha₀ hc
  rw [taperLambda,max_eq_right h.le,add_comm,← le_sub_iff_add_le,
    ← majorantReal_base hα h₂ z,majorantReal,← intervalIntegral.integral_sub hi hb]
  refine le_trans ?_ (intervalIntegral.integral_mono_interval le_rfl hc hd hnn hf)
  rw [mul_comm (2:ℝ) (log _ - _), mul_assoc]
  refine (mul_le_mul_of_nonneg_right hg' (by positivity)).trans ?_
  rw [← intervalIntegral.integral_mul_const]
  exact intervalIntegral.integral_mono_on hc (hg.mul_const _) hf'
    (fun _ hu => taperDiff_lower (hα.trans_le hu.1) ha₀ ((le_div_iff₀ ha₀).mp hu.2) hz)

end ShellAnalysis.V08
