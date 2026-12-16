import ShellAnalysis.Gamma08
import ShellAnalysis.TaperData08

/-! # Paper 1, §8.3. The normalized gamma taper

The gamma profile is used at the rescaled distance from the edge of
the interval. The total missing mass is bounded by 5/U, so U ≥ 10
suffices for a normalized height of at most two.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set Filter

def gammaRaw (U x : ℝ) : ℝ := gammaProfile (max 0 (U*(1/2-|x|)))

def gammaNorm (U : ℝ) : ℝ := ∫ x : ℝ, gammaRaw U x

def gammaTaper (U x : ℝ) : ℝ := gammaRaw U x / gammaNorm U

theorem gammaRaw_continuous (U : ℝ) : Continuous (gammaRaw U) := by
  have hf : Continuous gammaProfile := continuous_iff_continuousAt.mpr
    fun x => (gamma_derivative x).continuousAt
  exact hf.comp (show Continuous (fun x : ℝ => max 0 (U*(1/2-|x|))) by fun_prop)

theorem gammaRaw_support {U x : ℝ} (hu : 0 ≤ U) (hx : 1/2 ≤ |x|) : gammaRaw U x = 0 := by
  rw [gammaRaw,max_eq_left (mul_nonpos_of_nonneg_of_nonpos hu (sub_nonpos.mpr hx))]
  norm_num [gammaProfile]

theorem gammaRaw_bounds (U x : ℝ) : 0 ≤ gammaRaw U x ∧ gammaRaw U x ≤ 1 := by
  have hz : gammaProfile 0 = 0 := by norm_num [gammaProfile]
  have hw : 0 ≤ max 0 (U*(1/2-|x|)) := le_max_left _ _
  refine ⟨hz ▸ gamma_strictMono.monotone hw,?_⟩
  unfold gammaRaw gammaProfile
  exact sub_le_self _ (by positivity)

/-- A single substitution covers the integral of the profile and every
continuous function of it vanishing at zero, in particular its square. -/
theorem gammaRaw_integral {U : ℝ} (hu : 0 < U) {f : ℝ → ℝ}
    (hf : Continuous f) (h₀ : f 0 = 0) :
    (∫ x : ℝ, f (gammaRaw U x)) = 2/U * ∫ w in (0:ℝ)..U/2, f (gammaProfile w) := by
  let g := fun x => f (gammaRaw U x)
  have hg : Continuous g := hf.comp (gammaRaw_continuous U)
  have he (x : ℝ) : g (-x) = g x := by simp only [g,gammaRaw,abs_neg]
  have hs : Function.support g ⊆ Ioc (-(1/2:ℝ)) (1/2) := by
    intro x hx
    have h : |x| < 1/2 := by
      by_contra! hn
      apply hx
      exact (congrArg f (gammaRaw_support hu.le hn)).trans h₀
    exact ⟨(abs_lt.mp h).1,(abs_lt.mp h).2.le⟩
  have hneg : (∫ y in (0:ℝ)..1/2, g y) = ∫ y in (-(1/2:ℝ))..0, g y := by
    simpa only [neg_zero,he] using (intervalIntegral.integral_comp_neg (a := 0) (b := 1/2) g)
  have hpos : (∫ x in (0:ℝ)..1/2, g x) =
      U⁻¹ * ∫ w in (0:ℝ)..U/2, f (gammaProfile w) := by
    calc
      _ = ∫ x in (0:ℝ)..1/2, f (gammaProfile (U/2-U*x)) := by
        refine intervalIntegral.integral_congr fun x hx => ?_
        rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1/2)] at hx
        unfold g gammaRaw
        rw [abs_of_nonneg hx.1,max_eq_right (mul_nonneg hu.le (sub_nonneg.mpr hx.2)),
          show U*(1/2-x) = U/2-U*x by ring]
      _ = _ := by
        have h := intervalIntegral.integral_comp_sub_mul (a := 0) (b := 1/2)
          (fun w => f (gammaProfile w)) hu.ne' (U/2)
        simpa only [smul_eq_mul,show U/2-U*(1/2) = 0 by ring,mul_zero,sub_zero] using h
  rw [← intervalIntegral.integral_eq_integral_of_support_subset hs,
    ← intervalIntegral.integral_add_adjacent_intervals (hg.intervalIntegrable _ 0)
      (hg.intervalIntegrable _ _),← hneg,hpos]
  ring

theorem gamma_defect {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ (∫ w in (0:ℝ)..x, 1-gammaProfile w) ∧
      (∫ w in (0:ℝ)..x, 1-gammaProfile w) ≤ 5/2 := by
  have hf : IntegrableOn (fun w => 1-gammaProfile w) (Ioi 0) := by
    by_contra h
    have h' := gamma_mass
    rw [integral_undef h] at h'
    norm_num at h'
  have hn (w : ℝ) (hw : 0 ≤ w) : 0 ≤ 1-gammaProfile w := by
    unfold gammaProfile
    rw [sub_sub_cancel]
    positivity
  refine ⟨intervalIntegral.integral_nonneg hx (fun w hw => hn w hw.1),?_⟩
  rw [intervalIntegral.integral_of_le hx,← gamma_mass]
  refine setIntegral_mono_set hf ?_ (Eventually.of_forall fun _ h => h.1)
  exact (ae_restrict_iff' measurableSet_Ioi).mpr (ae_of_all _ fun w hw => hn w (le_of_lt hw))

theorem gamma_norm_formula {U : ℝ} (hu : 0 < U) :
    gammaNorm U = 1 - 2/U * ∫ w in (0:ℝ)..U/2, 1-gammaProfile w := by
  have hf : Continuous gammaProfile := continuous_iff_continuousAt.mpr
    fun w => (gamma_derivative w).continuousAt
  have he : gammaNorm U = 2/U * ∫ w in (0:ℝ)..U/2, gammaProfile w :=
    gammaRaw_integral (f := fun w : ℝ => w) hu continuous_id rfl
  rw [he,intervalIntegral.integral_sub intervalIntegrable_const (hf.intervalIntegrable _ _),
    intervalIntegral.integral_const,smul_eq_mul]
  field_simp
  ring

theorem gamma_norm {U : ℝ} (hu : 10 ≤ U) :
    1-5/U ≤ gammaNorm U ∧ gammaNorm U ≤ 1 := by
  have hu₀ : 0 < U := by linarith
  rw [gamma_norm_formula hu₀]
  obtain ⟨hl,hh⟩ := gamma_defect (by positivity : 0 ≤ U/2)
  refine ⟨sub_le_sub_left ?_ _,sub_le_self _ (mul_nonneg (by positivity) hl)⟩
  refine (mul_le_mul_of_nonneg_left hh (by positivity : 0 ≤ 2/U)).trans_eq ?_
  ring

theorem gamma_norm_half {U : ℝ} (hu : 10 ≤ U) : 1/2 ≤ gammaNorm U := by
  have hu₀ : 0 < U := by linarith
  refine le_trans ?_ (gamma_norm hu).1
  rw [le_sub_comm,div_le_iff₀ hu₀]
  linarith only [hu]

theorem gamma_taper {U : ℝ} (hu : 10 ≤ U) : IsTaper (gammaTaper U) := by
  have hhalf := gamma_norm_half hu
  have hn : 0 < gammaNorm U := by linarith only [hhalf]
  have hu₀ : 0 ≤ U := by linarith only [hu]
  refine ⟨(gammaRaw_continuous U).div_const _,
    fun x => div_nonneg (gammaRaw_bounds U x).1 hn.le,?_,?_,?_,?_⟩
  · intro x
    exact (div_le_iff₀ hn).mpr (by linarith only [hhalf,(gammaRaw_bounds U x).2])
  · intro x hx
    rw [gammaTaper,gammaRaw_support hu₀ hx,zero_div]
  · intro x y hxy
    exact div_le_div_of_nonneg_right (gamma_strictMono.monotone
      (max_le_max le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub_left hxy _) hu₀))) hn.le
  · unfold gammaTaper
    rw [integral_div]
    exact div_self hn.ne'

end ShellAnalysis.V08
