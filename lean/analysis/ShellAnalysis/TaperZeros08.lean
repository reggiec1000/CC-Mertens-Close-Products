import ShellAnalysis.TaperExcess08
import ShellAnalysis.TaperCovariance08
import ShellAnalysis.TaperInverse08

/-! # Appendix A.2. Pointwise majorization and the sum over zeros -/
noncomputable section
namespace ShellAnalysis.V08
open Real

theorem taper_majorizes {f : ℝ → ℝ} (hf : IsTaper f) {α a : ℝ}
    (hα : 0 < α) (hα' : α ≤ 1) (ha : 1 ≤ a) (z : ℝ) :
    log ((4+z^2)/(α^2+z^2)) + evenInverse (flatSpectrum a (taperLambda α a)) a z ≤
      evenInverse (majorantKernel α a) a z +
      evenInverse (taperSpectrum f a (taperLambda α a)) a z := by
  have ha' := zero_lt_one.trans_le ha
  have hl := taperLambda_nonneg α a
  rw [majorant_inverse hα hα' ha',taper_inverse hf ha',flat_inverse ha']
  rcases le_total |z*a| 1 with hz|hz
  · obtain ⟨h₀,h₁⟩ := hf.cos_near hz
    exact add_le_add (majorantReal_ge hα hα' ha' z)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ h₀ h₁ 2) (by positivity))
  · rw [flatCos_nonzero (abs_pos.mp (zero_lt_one.trans_le hz))]
    exact (taper_excess hα hα' ha hz).trans (le_add_of_nonneg_right (by positivity))

theorem taper_zero_sum (rh : RiemannHypothesis) {f : ℝ → ℝ} (hf : IsTaper f)
    {α a t : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 1 ≤ a)
    (hs : Summable (zeroTest (majorantKernel α a) a t))
    (hu : Summable (zeroTest (flatSpectrum a (taperLambda α a)) a t))
    (hv : Summable (zeroTest (taperSpectrum f a (taperLambda α a)) a t)) :
    Summable (zeroRatio α t) ∧
      (∑' ρ, zeroRatio α t ρ) + (∑' ρ, zeroTest (flatSpectrum a (taperLambda α a)) a t ρ) ≤
      (∑' ρ, zeroTest (majorantKernel α a) a t ρ) +
        ∑' ρ, zeroTest (taperSpectrum f a (taperLambda α a)) a t ρ := by
  have hsum := (majorant_zero_sum rh hα hα' (zero_lt_one.trans_le ha) hs).1
  refine ⟨hsum,?_⟩
  rw [← hsum.tsum_add hu,← hs.tsum_add hv]
  apply (hsum.add hu).tsum_le_tsum _ (hs.add hv)
  intro ρ
  simp only [zeroRatio,zeroTest,on_line rh,show (5/2-1/2:ℝ)^2 = 4 by norm_num,
    show 1/2+α-1/2 = α by ring,← mul_add]
  exact mul_le_mul_of_nonneg_left (taper_majorizes hf hα hα' ha _) (Nat.cast_nonneg _)

end ShellAnalysis.V08
