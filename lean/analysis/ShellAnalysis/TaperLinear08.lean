import ShellAnalysis.TaperPowers08

/-! # Paper 1, §7. Decay of tapered prime coefficients at the cutoff

The overlap of the two taper supports has length at most 1 − y.
This retains the factor 1 − y in the prime bound, including at y = 1. -/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set

variable {f : ℝ → ℝ}

theorem IsTaper.auto_linear (hf : IsTaper f) {y : ℝ} (hy : y ≤ 1) :
    taperAuto f y ≤ 4*(1-y) := by
  let g (x : ℝ) := f x * f (y-x)
  have hs : Function.support g ⊆ Ioc (y-1/2) (1/2) := by
    intro x hx
    constructor
    · by_contra! h
      apply hx
      have h' : 1/2 ≤ |y-x| := by linarith only [h,le_abs_self (y-x)]
      unfold g
      rw [hf.support _ h',mul_zero]
    · by_contra! h
      apply hx
      unfold g
      rw [hf.support _ (h.le.trans (le_abs_self x)),zero_mul]
  have hc : Continuous g := hf.cont.mul (hf.cont.comp (continuous_const.sub continuous_id))
  have hbound : g ≤ fun _ => (4:ℝ) := by
    intro x
    exact (mul_le_mul (hf.bound x) (hf.bound (y-x)) (hf.nonneg _) (by norm_num)).trans_eq
      (by norm_num)
  change (∫ x : ℝ, g x) ≤ _
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs]
  refine (intervalIntegral.integral_mono (by linarith only [hy]) (hc.intervalIntegrable _ _)
    intervalIntegrable_const hbound).trans_eq ?_
  rw [intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem taper_coeff_quadratic (hf : IsTaper f) {α a U : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hu : 0 ≤ U) (hD : max (log (1/(α*a))) 0 ≤ 2*U)
    {p : ℕ} (hp : p ∈ primeCutoff a) :
    ‖taperPrime f α a p‖ ≤ 50*(1+U*(log p/a)*(1-log p/a)) := by
  obtain ⟨hpr,hcut⟩ := mem_primeCutoff.mp hp
  have hlog := (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hcut
  let y := log p / a
  have hy : 0 ≤ y := div_nonneg (log_natCast_nonneg p) ha.le
  have hy' : y ≤ 1 := (div_le_one ha).mpr hlog
  have h₀ := sub_nonneg.mpr hy'
  have hauto : 0 ≤ taperAuto f y := integral_nonneg fun _ => mul_nonneg (hf.nonneg _) (hf.nonneg _)
  have hdiff : |taperAuto f y - (1-y)| ≤ 3*(1-y) := by
    rw [abs_le]
    constructor <;> linarith only [hauto,hf.auto_linear hy',hy']
  have hl := taperLambda_nonneg α a
  have hl' : taperLambda α a ≤ 2*U := max_le (by positivity)
    (by linarith only [(le_max_left _ _).trans hD])
  have hcorr : |taperCorrection f a (taperLambda α a) p 1| ≤ 12*U*y*(1-y) := by
    simp only [taperCorrection,Nat.cast_one,one_mul,div_one]
    rw [abs_mul,abs_neg]
    change |2*taperLambda α a*y| * |taperAuto f y - (1-y)| ≤ _
    rw [abs_of_nonneg (by positivity : 0 ≤ 2*taperLambda α a*y)]
    have hs : 2*taperLambda α a*y ≤ 4*U*y := mul_le_mul_of_nonneg_right
      (by linarith only [hl']) hy
    exact (mul_le_mul hs hdiff (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have hbase := coefficient_bound hα ha p hp 1 le_rfl
    (by simpa only [Nat.cast_one,one_mul] using hlog)
  simp only [Nat.cast_one,one_mul,div_one] at hbase
  change ‖explicitCoeff α a p 1‖ ≤ 5*(1+y*(1-y)*max (log (1/(α*a))) 0) at hbase
  change _ ≤ 50*(1+U*y*(1-y))
  refine (norm_add_le _ _).trans ?_
  rw [Complex.norm_real,Real.norm_eq_abs]
  linarith only [hbase,hcorr,mul_le_mul_of_nonneg_left hD (mul_nonneg hy h₀),
    mul_nonneg hu (mul_nonneg hy h₀)]

theorem taper_coeff_linear (hf : IsTaper f) {α a U : ℝ}
    (hα : 0 < α) (ha : 0 < a) (hu : 0 ≤ U) (hD : max (log (1/(α*a))) 0 ≤ 2*U)
    {p : ℕ} (hp : p ∈ primeCutoff a) :
    ‖taperPrime f α a p‖ ≤ 50*(1+U*(1-log p/a)) := by
  obtain ⟨hpr,hcut⟩ := mem_primeCutoff.mp hp
  have hlog := (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hcut
  have hy := (div_le_one ha).mpr hlog
  refine (taper_coeff_quadratic hf hα ha hu hD hp).trans ?_
  have h := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hu hy) (sub_nonneg.mpr hy)
  linarith only [h]

end ShellAnalysis.V08
