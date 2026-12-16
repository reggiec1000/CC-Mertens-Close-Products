import ShellAnalysis.MajorantSeries08

/-! # Appendix A.1. The prime-power side of the explicit formula

The Fourier sum below is positive in sign convention, so its negative
has the desired lower endpoint at α and the opposite term at 2.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

def fourierPrimes (K : ℝ → ℝ) (a t : ℝ) : ℂ :=
  ∑ p ∈ primeCutoff a, ∑ b ∈ insert 1 (higherPowers a p),
    ((log p * K ((b:ℝ)*log p) : ℝ) : ℂ) / (√(p:ℝ) : ℂ)^b * wave (p^b) t

def shiftedPrimes (α a t : ℝ) : ℂ :=
  primePoly a (explicitPrime α a) t + powerTail α a t

private theorem shifted_value (β a : ℝ) (p b : ℕ) :
    explicitCoeff β a p b =
      ((-log p * kernelSeries β a ((b:ℝ)*log p) : ℝ) : ℂ) := by
  unfold explicitCoeff kernelSeries
  dsimp only
  rw [mul_assoc, ← tsum_mul_left]
  congr 2
  apply tsum_congr
  intro j
  let z := (b:ℝ)*log p
  rw [show -(β*((b:ℝ)*log p+j*a)) = -β*z + -(j:ℝ)*β*a by unfold z; ring,
    show -(β*(((j:ℝ)+2)*a-(b:ℝ)*log p)) = -β*z + (2*β*z-((j:ℝ)+2)*β*a) by unfold z; ring,
    exp_add, exp_add]
  unfold z
  ring

private theorem shifted_sum (β a t : ℝ) :
    shiftedPrimes β a t = ∑ p ∈ primeCutoff a, ∑ b ∈ insert 1 (higherPowers a p),
      explicitCoeff β a p b / (√(p:ℝ) : ℂ)^b * wave (p^b) t := by
  rw [shiftedPrimes,primePoly,powerTail,← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hn : 1 ∉ higherPowers a p := fun h =>
    (by decide : ¬ (2:ℕ) ≤ 1) (mem_Ico.mp (mem_filter.mp h).1).1
  rw [sum_insert hn,pow_one,pow_one]
  rfl

theorem fourierPrimes_eq {α a : ℝ} (hα : 0 < α) (hα' : α ≤ 1) (ha : 0 < a)
    (t : ℝ) :
    fourierPrimes (majorantKernel α a) a t = shiftedPrimes 2 a t - shiftedPrimes α a t := by
  rw [fourierPrimes,shifted_sum,shifted_sum,← sum_sub_distrib]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hpr,hpa⟩ := mem_primeCutoff.mp hp
  have hl := log_pos (Nat.one_lt_cast.mpr hpr.one_lt : (1:ℝ) < p)
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun b hb => ?_
  have hh : 1 ≤ b ∧ (b:ℝ)*log p ≤ a := by
    rcases mem_insert.mp hb with rfl|h
    · rw [Nat.cast_one,one_mul]
      exact ⟨le_rfl,(log_le_log (Nat.cast_pos.mpr hpr.pos) hpa).trans_eq (log_exp a)⟩
    · obtain ⟨h₁,h₂⟩ := mem_filter.mp h
      exact ⟨(by decide : 1 ≤ (2:ℕ)).trans (mem_Ico.mp h₁).1,h₂⟩
  rw [majorantKernel_series ha (mul_pos (Nat.cast_pos.mpr hh.1) hl) hh.2 hα hα',
    shifted_value, shifted_value, ← sub_mul, ← sub_div, ← Complex.ofReal_sub]
  congr 3
  ring

end ShellAnalysis.V08
