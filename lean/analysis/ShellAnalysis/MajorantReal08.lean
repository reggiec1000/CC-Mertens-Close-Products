import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Paper 1, Appendix A.1. The real kernel

Use u = v/(2π) and a = 2πΔ. This is the real integral in (MDelta).
Its identification with the inverse Fourier transform is a separate step.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

def majorantReal (α a z : ℝ) : ℝ :=
  ∫ u in α..(2:ℝ), (2*u/(u^2+z^2)) *
    ((1-2*exp (-(u*a))*cos (z*a)+exp (-(u*a))^2)/(1-exp (-(u*a)))^2)

private theorem base_continuous {α : ℝ} (hα : 0 < α) (z : ℝ) :
    ContinuousOn (fun u => 2*u/(u^2+z^2)) (Icc α 2) := by
  have h₁ : Continuous (fun u : ℝ => 2*u) := by fun_prop
  have h₂ : Continuous (fun u : ℝ => u^2+z^2) := by fun_prop
  refine h₁.continuousOn.div h₂.continuousOn ?_
  intro u hu
  have h : 0 < u := hα.trans_le hu.1
  exact (by positivity : 0 < u^2+z^2).ne'

private theorem base_integrable {α : ℝ} (hα : 0 < α) (h₂ : α ≤ 2) (z : ℝ) :
    IntervalIntegrable (fun u => 2*u/(u^2+z^2)) volume α 2 :=
  (base_continuous hα z).intervalIntegrable_of_Icc h₂

theorem majorantReal_integrable {α a : ℝ} (hα : 0 < α) (h₂ : α ≤ 2)
    (ha : 0 < a) (z : ℝ) :
    IntervalIntegrable (fun u => (2*u/(u^2+z^2)) *
      ((1-2*exp (-(u*a))*cos (z*a)+exp (-(u*a))^2)/(1-exp (-(u*a)))^2))
      volume α 2 := by
  apply ContinuousOn.intervalIntegrable_of_Icc h₂
  have hn : Continuous (fun u : ℝ => 1-2*exp (-(u*a))*cos (z*a)+exp (-(u*a))^2) :=
    by fun_prop
  have hd : Continuous (fun u : ℝ => (1-exp (-(u*a)))^2) := by fun_prop
  refine (base_continuous hα z).mul (hn.continuousOn.div hd.continuousOn ?_)
  intro u hu
  have h : 0 < u := hα.trans_le hu.1
  have hex : exp (-(u*a)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h ha))
  exact pow_ne_zero 2 (sub_pos.mpr hex).ne'

theorem majorantReal_base {α : ℝ} (hα : 0 < α) (h₂ : α ≤ 2) (z : ℝ) :
    (∫ u in α..(2:ℝ), 2*u/(u^2+z^2)) = log ((4+z^2)/(α^2+z^2)) := by
  have hd (u : ℝ) (hu : u ∈ uIcc α 2) :
      HasDerivAt (fun x => log (x^2+z^2)) (2*u/(u^2+z^2)) u := by
    rw [uIcc_of_le h₂] at hu
    have h : 0 < u := hα.trans_le hu.1
    have hne : u^2+z^2 ≠ 0 := by positivity
    simpa using ((hasDerivAt_pow 2 u).add_const (z^2)).log hne
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (base_integrable hα h₂ z),
    log_div (by positivity) (by positivity)]
  norm_num

theorem majorantReal_ge {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a)
    (z : ℝ) : log ((4+z^2)/(α^2+z^2)) ≤ majorantReal α a z := by
  have h₂ : α ≤ 2 := by linarith only [hα']
  rw [← majorantReal_base hα h₂ z, majorantReal]
  apply intervalIntegral.integral_mono_on h₂ (base_integrable hα h₂ z)
    (majorantReal_integrable hα h₂ ha z)
  intro u hu
  have h : 0 < u := hα.trans_le hu.1
  have hex : exp (-(u*a)) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr (mul_pos h ha))
  apply le_mul_of_one_le_right (by positivity)
  apply (one_le_div (pow_pos (sub_pos.mpr hex) 2)).mpr
  linarith only [mul_le_mul_of_nonneg_left (cos_le_one (z*a)) (exp_pos (-(u*a))).le]

/-- Avoid a split at 1/a by bounding the geometric denominator directly. -/
private theorem ratio_upper {v : ℝ} (hv : 0 < v) (w : ℝ) :
    (1-2*exp (-v)*cos w+exp (-v)^2)/(1-exp (-v))^2 ≤ 8*(1+1/v^2) := by
  have h := exp_pos (-v)
  have h₁ : exp (-v) < 1 := exp_lt_one_iff.mpr (neg_lt_zero.mpr hv)
  have hnum : 1-2*exp (-v)*cos w+exp (-v)^2 ≤ 4 := by
    nlinarith only [mul_le_mul_of_nonneg_left (neg_one_le_cos w) h.le,
      pow_le_pow_left₀ h.le h₁.le 2, h₁]
  have hgeo : 1/(1-exp (-v)) ≤ 1+1/v := by
    rw [div_le_iff₀ (sub_pos.mpr h₁), exp_neg]
    have hp := exp_pos v
    field_simp
    linarith only [add_one_le_exp v]
  calc
    _ ≤ 4 / (1-exp (-v))^2 := div_le_div_of_nonneg_right hnum (sq_nonneg _)
    _ = 4 * (1/(1-exp (-v)))^2 := by rw [div_pow,one_pow,mul_one_div]
    _ ≤ 4 * (1+1/v)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (div_nonneg zero_le_one (sub_nonneg.mpr h₁.le)) hgeo _) (by norm_num)
    _ ≤ _ := by
      rw [show 1/v^2 = (1/v)^2 by rw [div_pow, one_pow]]
      linarith only [sq_nonneg (1-1/v)]

private theorem tail_integral {α : ℝ} (hα : 0 < α) (h₂ : α ≤ 2) (a : ℝ) :
    IntervalIntegrable (fun u => 16*u + 16/a^2*u⁻¹) volume α 2 ∧
    (∫ u in α..(2:ℝ), 16*u + 16/a^2*u⁻¹) =
      32 - 8*α^2 + 16/a^2 * (log 2 - log α) := by
  have hcont : ContinuousOn (fun u : ℝ => u⁻¹) (Icc α 2) :=
    continuousOn_id.inv₀ fun _ hu => (hα.trans_le hu.1).ne'
  have hu : Continuous (fun u : ℝ => 16*u) := by fun_prop
  have hi : IntervalIntegrable (fun u => 16*u + 16/a^2*u⁻¹) volume α 2 :=
    (hu.continuousOn.add (continuousOn_const.mul hcont)).intervalIntegrable_of_Icc h₂
  have hd (u : ℝ) (hu : u ∈ uIcc α 2) :
      HasDerivAt (fun x => 8*x^2 + 16/a^2*log x) (16*u + 16/a^2*u⁻¹) u := by
    rw [uIcc_of_le h₂] at hu
    convert ((hasDerivAt_pow 2 u).const_mul (8:ℝ)).add
      ((hasDerivAt_log (hα.trans_le hu.1).ne').const_mul (16/a^2)) using 1
    norm_num
    ring
  refine ⟨hi,?_⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hi]
  ring

/-- Uniform real tail bound in the parameter range of the majorant lemma. -/
theorem majorantReal_tail {α a z : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 1 ≤ a)
    (hlog : log (1/α) ≤ 10*a) (hz : 1 ≤ |z|) :
    |majorantReal α a z| ≤ 208/z^2 := by
  have h₂ : α ≤ 2 := by linarith only [hα']
  have ha' := zero_lt_one.trans_le ha
  have hz' := abs_pos.mp (zero_lt_one.trans_le hz)
  have hnn : 0 ≤ majorantReal α a z := by
    refine le_trans (log_nonneg ?_) (majorantReal_ge hα hα' ha' z)
    apply (one_le_div (by positivity : 0 < α^2+z^2)).mpr
    nlinarith only [pow_le_pow_left₀ hα.le hα' 2]
  obtain ⟨hi,he⟩ := tail_integral hα h₂ a
  rw [abs_of_nonneg hnn, le_div_iff₀ (sq_pos_iff.mpr hz'), mul_comm, majorantReal,
    ← intervalIntegral.integral_const_mul]
  refine (intervalIntegral.integral_mono_on h₂
    ((majorantReal_integrable hα h₂ ha' z).const_mul (z^2)) hi ?_).trans ?_
  · intro u hu
    have hp := hα.trans_le hu.1
    have hfrac : z^2*(2*u/(u^2+z^2)) ≤ 2*u := by
      rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < u^2+z^2)]
      linarith only [show 0 ≤ 2*u*u^2 by positivity]
    rw [← mul_assoc]
    refine (mul_le_mul_of_nonneg_left (ratio_upper (mul_pos hp ha') (z*a))
      (by positivity)).trans ((mul_le_mul_of_nonneg_right hfrac (by positivity)).trans_eq ?_)
    field_simp
    ring
  · rw [he]
    have hsum : log 2 - log α ≤ 11*a := by
      rw [one_div, log_inv] at hlog
      linarith only [hlog,ha,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    have hbound : 16/a^2 * (log 2 - log α) ≤ 176 := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (sq_pos_of_pos ha')]
      nlinarith only [hsum, mul_le_mul_of_nonneg_left ha ha'.le]
    linarith only [hbound,sq_nonneg α]

end ShellAnalysis.V08
