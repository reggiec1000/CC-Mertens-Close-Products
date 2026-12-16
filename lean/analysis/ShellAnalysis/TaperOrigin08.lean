import ShellAnalysis.TaperGamma08

/-! # Paper 1, §8.3. Cost of the normalized taper at frequency zero

Centering the profile at its mean gives the lower bound. Centering it
at one instead gives an upper bound using the half-line square integral.
This avoids evaluating a remainder term in the normalization expansion.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real MeasureTheory Set Filter

private theorem origin_integral {U : ℝ} (hu : 10 ≤ U) :
    taperAuto (gammaTaper U) 0 * (gammaNorm U)^2 =
      2/U * ∫ w in (0:ℝ)..U/2, (gammaProfile w)^2 := by
  have hu₀ : 0 < U := by linarith only [hu]
  have hn : 0 < gammaNorm U := by linarith only [gamma_norm_half hu]
  have he (x : ℝ) : gammaTaper U x * gammaTaper U (0-x) =
      (gammaRaw U x)^2/(gammaNorm U)^2 := by
    rw [zero_sub,(gamma_taper hu).even,gammaTaper,← sq,div_pow]
  unfold taperAuto
  simp_rw [he]
  rw [integral_div,div_mul_cancel₀ _ (sq_pos_of_pos hn).ne']
  exact gammaRaw_integral (f := fun x : ℝ => x^2) hu₀ (by fun_prop) (by norm_num)
private theorem origin_centered {U : ℝ} (hu : 10 ≤ U) (c : ℝ) :
    taperAuto (gammaTaper U) 0 * (gammaNorm U)^2 - 2*c*gammaNorm U + c^2 =
      2/U * ∫ w in (0:ℝ)..U/2, (c - gammaProfile w)^2 := by
  have hu₀ : 0 < U := by linarith only [hu]
  have hf : Continuous gammaProfile := continuous_iff_continuousAt.mpr
    fun x => (gamma_derivative x).continuousAt
  have hs : IntervalIntegrable (fun x => (gammaProfile x)^2) volume 0 (U/2) :=
    (hf.pow 2).intervalIntegrable _ _
  have hg : IntervalIntegrable (fun x => 2*c*gammaProfile x) volume 0 (U/2) :=
    (hf.intervalIntegrable _ _).const_mul _
  have he : (∫ w in (0:ℝ)..U/2, (c - gammaProfile w)^2) =
      (∫ w in (0:ℝ)..U/2, (gammaProfile w)^2) -
      2*c * (∫ w in (0:ℝ)..U/2, gammaProfile w) + U/2 * c^2 := by
    have h₁ (w : ℝ) : (c - gammaProfile w)^2 = (gammaProfile w)^2 - 2*c*gammaProfile w + c^2 := by ring
    simp_rw [h₁]
    rw [intervalIntegral.integral_add (hs.sub hg) intervalIntegrable_const,
      intervalIntegral.integral_sub hs hg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const,smul_eq_mul,sub_zero]
  have hn : gammaNorm U = 2/U * ∫ w in (0:ℝ)..U/2, gammaProfile w :=
    gammaRaw_integral (f := fun w : ℝ => w) hu₀ continuous_id rfl
  rw [origin_integral hu,hn,he]
  field_simp

private theorem origin_cut {U : ℝ} (hu : 0 < U) :
    2/U * (∫ w in (0:ℝ)..U/2, (1 - gammaProfile w)^2) ≤ gammaCost/U := by
  have hi : IntegrableOn (fun w => (1 - gammaProfile w)^2) (Ioi 0) := by
    by_contra h
    have he := gamma_cost
    rw [gammaCost,integral_undef h] at he
    norm_num at he
  rw [intervalIntegral.integral_of_le (by positivity : 0 ≤ U/2), gammaCost,div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hu.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0:ℝ) ≤ 2)
  exact setIntegral_mono_set hi (Eventually.of_forall fun _ => sq_nonneg _)
    (Eventually.of_forall fun _ h => h.1)

theorem gamma_origin {U : ℝ} (hu : 10 ≤ U) :
    1 ≤ taperAuto (gammaTaper U) 0 ∧
      taperAuto (gammaTaper U) 0 - 1 ≤ gammaCost/(U*(gammaNorm U)^2) := by
  have hu₀ : 0 < U := by linarith only [hu]
  have hn : 0 < gammaNorm U := by linarith only [gamma_norm_half hu]
  have hs := sq_pos_of_pos hn
  constructor
  · have h : 0 ≤ 2/U * ∫ w in (0:ℝ)..U/2, (gammaNorm U - gammaProfile w)^2 :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg
        (by positivity) (fun _ _ => sq_nonneg _))
    apply le_of_mul_le_mul_right _ hs
    linarith only [h,origin_centered hu (gammaNorm U)]
  · rw [← div_div,le_div_iff₀ hs]
    linarith only [origin_cut hu₀,origin_centered hu 1,sq_nonneg (gammaNorm U-1)]

end ShellAnalysis.V08
