import ShellAnalysis.Coefficient08

/-! # Paper 1, §8.2. Approaching the sharp coefficient from inside the range

Keep b at the optimizer for η* = 66/107. Choose a strictly smaller η
so the second term increases by exactly ε/2. Thus the scalar optimization
does not require the dispersion bound at its endpoint.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real

theorem sharp_choice {ε : ℝ} (he : 0 < ε) :
    ∃ b η : ℝ, 0 < b ∧ b ≤ 1 ∧ 0 < η ∧ η < 66/107 ∧
      1/b + (2 * gammaVariance * exp (gammaCost - 1) / η)*b < cStar + ε := by
  let M := 2 * gammaVariance * exp (gammaCost - 1)
  let ω := M / (66/107)
  let b := 1 / √ω
  have hM : 0 < M := by unfold M; rw [gamma_variance]; positivity
  have hω : 0 < ω := by unfold ω; positivity
  have hb : 0 < b := coefficient_optimal.2.1
  have hopt : 1/b + ω*b = cStar := coefficient_optimal.2.2
  have hb₁ : b ≤ 1 := by
    have hleft : 1/b = √ω := by simp [b]
    have hright : ω*b = √ω := by
      rw [show b = 1 / √ω from rfl, mul_one_div, div_eq_iff (sqrt_pos.mpr hω).ne',
        ← sq, sq_sqrt hω.le]
    apply (div_le_one (sqrt_pos.mpr hω)).mpr
    linarith only [hopt,hleft,hright,cStar_bounds.1]
  let η := M*b/(ω*b + ε/2)
  have hd : 0 < ω*b + ε/2 := by positivity
  have hη : 0 < η := div_pos (mul_pos hM hb) hd
  have hη' : η < 66/107 := by
    have hm : M*b = ω*b*(66/107) := by
      unfold ω
      rw [div_mul_eq_mul_div, div_mul_cancel₀ _ (by norm_num : (66:ℝ)/107 ≠ 0)]
    apply (div_lt_iff₀ hd).mpr
    linarith only [hm,he]
  have hterm : M/η*b = ω*b + ε/2 := by
    rw [div_mul_eq_mul_div, div_eq_iff hη.ne']
    exact (mul_div_cancel₀ _ hd.ne').symm
  refine ⟨b,η,hb,hb₁,hη,hη',?_⟩
  change 1/b + M/η*b < cStar + ε
  linarith only [hterm,hopt,he]

end ShellAnalysis.V08
