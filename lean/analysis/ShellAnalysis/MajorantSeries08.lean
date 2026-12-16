import ShellAnalysis.MajorantKernel08
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Appendix A.1. Integrating the geometric series at positive frequencies

Work directly with the difference of two exponentials. On the entire
interval from α to 2 it is nonnegative and dominated by a single
summable geometric derivative, including the endpoint z = a.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory

private theorem geometric_slope {v : ℝ} (hv : 0 < v) :
    HasSum (fun j : ℕ => ((j:ℝ)+1) * exp (-v*j)) (1 / (1-exp (-v))^2) := by
  have hr : exp (-v) < 1 := exp_lt_one_iff.mpr (neg_neg_of_pos hv)
  have h₁ := hasSum_coe_mul_geometric_of_norm_lt_one
    (by rwa [Real.norm_of_nonneg (exp_pos _).le] : ‖exp (-v)‖ < 1)
  have h₂ := hasSum_geometric_of_lt_one (exp_pos (-v)).le hr
  have he : exp (-v)/(1-exp (-v))^2 + (1-exp (-v))⁻¹ = 1/(1-exp (-v))^2 := by
    have hne := (sub_pos.mpr hr).ne'
    field_simp
    ring
  rw [← he]
  simpa only [add_mul, one_mul, Real.exp_mul_natCast] using h₁.add h₂

private def slopeTerm (a z : ℝ) (j : ℕ) (u : ℝ) : ℝ :=
  ((j:ℝ)+1) * (exp (-(u*(z+j*a))) - exp (-(u*(((j:ℝ)+2)*a-z))))

private theorem slope_sum {a u : ℝ} (ha : 0 < a) (hu : 0 < u) (z : ℝ) :
    HasSum (fun j => slopeTerm a z j u)
      ((exp (-(u*z)) - exp (-(u*(2*a-z)))) / (1-exp (-(u*a)))^2) := by
  have hs := (geometric_slope (mul_pos hu ha)).mul_right
    (exp (-(u*z)) - exp (-(u*(2*a-z))))
  rw [one_div, inv_mul_eq_div] at hs
  apply hs.congr_fun
  intro j
  unfold slopeTerm
  rw [show -(u*(z+j*a)) = -(u*a)*j + -(u*z) by ring,
    show -(u*(((j:ℝ)+2)*a-z)) = -(u*a)*j + -(u*(2*a-z)) by ring, exp_add, exp_add]
  ring

private theorem integral_slope {a z α : ℝ} (ha : 0 < a) (hz : 0 < z) (hza : z ≤ a)
    (hα : 0 < α) (hα' : α ≤ 1) :
    HasSum (fun j => ∫ u in α..(2:ℝ), slopeTerm a z j u) (majorantKernel α a z) := by
  unfold majorantKernel
  have hle : α ≤ 2 := by linarith only [hα']
  have hsum := (geometric_slope (mul_pos hα ha)).summable
  refine intervalIntegral.hasSum_integral_of_dominated_convergence
    (fun (j : ℕ) (_ : ℝ) => ((j:ℝ)+1)*exp (-(α*a)*j)) (fun j => ?_) (fun j => ?_)
    (ae_of_all _ fun _ _ => hsum) intervalIntegrable_const ?_
  · exact (show Continuous (slopeTerm a z j) by unfold slopeTerm; fun_prop).aestronglyMeasurable
  · filter_upwards with u hu
    rw [Set.uIoc_of_le hle] at hu
    have hu' := hα.trans hu.1
    have hn : 0 ≤ exp (-(u*(z+j*a))) - exp (-(u*(((j:ℝ)+2)*a-z))) :=
      sub_nonneg.mpr (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left (by linarith only [hza]) hu'.le)))
    rw [slopeTerm,Real.norm_of_nonneg (mul_nonneg (by positivity) hn)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (sub_le_self _ (exp_pos _).le).trans (exp_le_exp.mpr ?_)
    have hh := mul_le_mul_of_nonneg_right hu.1.le (by positivity : 0 ≤ (j:ℝ)*a)
    linarith only [hh,mul_pos hu' hz]
  · filter_upwards with u hu
    rw [Set.uIoc_of_le hle] at hu
    exact slope_sum ha (hα.trans hu.1) z

private theorem integral_decay {w : ℝ} (hw : 0 < w) (α : ℝ) :
    (∫ u in α..(2:ℝ), exp (-(u*w))) = exp (-(α*w))/w - exp (-(2*w))/w := by
  have hd (u : ℝ) : HasDerivAt (fun x : ℝ => -exp (-(x*w))/w) (exp (-(u*w))) u := by
    refine (((((hasDerivAt_id' u).mul_const w).neg).exp).neg.div_const w).congr_deriv ?_
    simp only [Pi.neg_apply]
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun u _ => hd u)
    ((show Continuous (fun u : ℝ => exp (-(u*w))) by fun_prop).intervalIntegrable _ _)]
  ring

private def laplaceValue (β a z : ℝ) (j : ℕ) : ℝ :=
  ((j:ℝ)+1) * (exp (-(β*(z+j*a))) / (z+j*a) -
    exp (-(β*(((j:ℝ)+2)*a-z))) / (((j:ℝ)+2)*a-z))

private theorem summable_value {a z β : ℝ} (ha : 0 < a) (hz : 0 < z) (hza : z ≤ a)
    (hb : 0 < β) : Summable (laplaceValue β a z) := by
  have hsum : Summable (fun j : ℕ => ((j:ℝ)+1)*exp (-(β*a)*j)/z) :=
    (geometric_slope (mul_pos hb ha)).summable.div_const z
  refine hsum.of_nonneg_of_le (fun j => ?_) (fun j => ?_)
  · have hw : z+j*a ≤ ((j:ℝ)+2)*a-z := by linarith only [hza]
    unfold laplaceValue
    exact mul_nonneg (by positivity : 0 ≤ (j:ℝ)+1) (sub_nonneg.mpr
      (div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_left hw hb.le))) (by positivity) hw))
  · have hw : 0 < ((j:ℝ)+2)*a-z := by
      linarith only [hz,hza,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
    unfold laplaceValue
    rw [mul_div_assoc]
    refine mul_le_mul_of_nonneg_left ((sub_le_self _ (by positivity)).trans ?_) (by positivity)
    exact div_le_div₀ (exp_pos _).le (exp_le_exp.mpr (by linarith only [mul_pos hb hz]))
      hz (le_add_of_nonneg_right (by positivity))

theorem majorantKernel_series {a z α : ℝ} (ha : 0 < a) (hz : 0 < z) (hza : z ≤ a)
    (hα : 0 < α) (hα' : α ≤ 1) :
    majorantKernel α a z = kernelSeries α a z - kernelSeries 2 a z := by
  have hs := (summable_value ha hz hza hα).hasSum.sub
    (summable_value ha hz hza (show (0:ℝ) < 2 by norm_num)).hasSum
  refine (integral_slope ha hz hza hα hα').unique (hs.congr_fun ?_)
  intro j
  have hw : 0 < ((j:ℝ)+2)*a-z := by
    linarith only [hz,hza,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
  have hi (w : ℝ) : IntervalIntegrable (fun u : ℝ => exp (-(u*w))) volume α 2 :=
    (show Continuous (fun u : ℝ => exp (-(u*w))) by fun_prop).intervalIntegrable _ _
  simp only [slopeTerm,laplaceValue,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub (hi _) (hi _),integral_decay hw,
    integral_decay (by positivity : 0 < z + j*a)]
  ring

end ShellAnalysis.V08
