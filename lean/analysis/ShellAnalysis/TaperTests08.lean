import ShellAnalysis.TaperInverse08
import ShellAnalysis.TaperFlat08
import ShellAnalysis.TaperShapeMono08

/-! # Appendix A.2. Uniform admissibility of both correction terms

The original explicit formula only needs monotone transforms. We
apply it to each of the two spectra individually. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Set

private theorem correction_tail {L a z c : ℝ} (ha : 1 ≤ a) (hl : 0 ≤ L)
    (hl' : L ≤ 10*a) (hz : 1 ≤ |z|) (hc : |z*a*c| ≤ 10) :
    |2*L*c^2| ≤ 2000/z^2 := by
  have ha₀ := zero_lt_one.trans_le ha
  have hz₀ := abs_pos.mp (zero_lt_one.trans_le hz)
  have h₁ : (z*a*c)^2 ≤ 100 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hc 2
    rw [sq_abs] at h
    exact h.trans (by norm_num)
  have h₂ : 2*L ≤ 20*a^2 := by
    linarith only [hl',mul_le_mul_of_nonneg_left ha ha₀.le]
  rw [abs_of_nonneg (by positivity),le_div_iff₀ (sq_pos_of_ne_zero hz₀)]
  linarith only [h₁,mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ c^2*z^2)]

theorem flat_test {a L : ℝ} (ha : 1 ≤ a) (hl : 0 ≤ L) (hl' : L ≤ 10*a) :
    EvenTest (flatSpectrum a L) a 2000 := by
  have ha₀ := zero_lt_one.trans_le ha
  refine ⟨(by unfold flatSpectrum; fun_prop),?_,?_,?_,?_,?_⟩
  · intro x _ y _ h
    exact mul_le_mul_of_nonneg_left (sub_le_sub_left (div_le_div_of_nonneg_right h ha₀.le) _)
      (by positivity : 0 ≤ 2*L/a)
  · simp [flatSpectrum,ha₀.ne']
  · simp only [flatSpectrum,zero_div,sub_zero,mul_one]
    exact (div_le_iff₀ ha₀).mpr (by linarith only [hl',ha])
  · intro z
    rw [flat_inverse ha₀]
    positivity
  · intro z hz
    rw [flat_inverse ha₀]
    apply correction_tail ha hl hl' hz
    have hn := mul_ne_zero (abs_pos.mp (zero_lt_one.trans_le hz)) ha₀.ne'
    rw [flatCos_nonzero hn,mul_div_cancel₀ _ hn,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith only [abs_sin_le_one (z*a/2)]

theorem taper_test {f : ℝ → ℝ} (hf : IsTaper f)
    (ht : ∀ u : ℝ, u ≠ 0 → |u * taperCos f u| ≤ 10)
    {a L : ℝ} (ha : 1 ≤ a) (hl : 0 ≤ L) (hl' : L ≤ 10*a) :
    EvenTest (taperSpectrum f a L) a 2000 := by
  have ha₀ := zero_lt_one.trans_le ha
  have hmem (x : ℝ) (hx : x ∈ Icc 0 a) : x/a ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 ha₀.le,(div_le_one ha₀).mpr hx.2⟩
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact (continuous_const.mul (hf.auto_cont.comp (continuous_id.div_const a))).continuousOn
  · intro x hx y hy h
    exact mul_le_mul_of_nonneg_left (hf.auto_mono (hmem x hx) (hmem y hy)
      (div_le_div_of_nonneg_right h ha₀.le)) (by positivity : 0 ≤ 2*L/a)
  · rw [taperSpectrum,div_self ha₀.ne',hf.auto_support _ (by norm_num),mul_zero]
  · rw [taperSpectrum,zero_div]
    have h : 2*L/a ≤ 20 := (div_le_iff₀ ha₀).mpr (by linarith only [hl'])
    exact (mul_le_mul_of_nonneg_left hf.auto_bound (by positivity : 0 ≤ 2*L/a)).trans
      (by linarith only [h])
  · intro z
    rw [taper_inverse hf ha₀]
    positivity
  · intro z hz
    rw [taper_inverse hf ha₀]
    exact correction_tail ha hl hl' hz
      (ht _ (mul_ne_zero (abs_pos.mp (zero_lt_one.trans_le hz)) ha₀.ne'))

end ShellAnalysis.V08
