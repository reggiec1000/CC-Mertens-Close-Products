import ShellAnalysis.TaperData08
import ShellAnalysis.TaperExPoint08

/-! # Paper 1, §7. Signed prime-power corrections

The scalar L is the amount removed from the original triangle and
placed on the autocorrelation. This sign matters at the right edge. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

def taperCorrection (f : ℝ → ℝ) (a L : ℝ) (p b : ℕ) : ℝ :=
  let y := ((b:ℝ)*log p)/a
  (-(2*L*y/(b:ℝ))) * (taperAuto f y - (1-y))

def taperCoeff (f : ℝ → ℝ) (α a : ℝ) (p b : ℕ) : ℂ :=
  explicitCoeff α a p b + (taperCorrection f a (taperLambda α a) p b : ℂ)

def taperPrime (f : ℝ → ℝ) (α a : ℝ) (p : ℕ) : ℂ := taperCoeff f α a p 1

def taperPowers (f : ℝ → ℝ) (α a t : ℝ) : ℂ :=
  ∑ p ∈ primeCutoff a, ∑ b ∈ higherPowers a p,
    taperCoeff f α a p b / (√(p:ℝ) : ℂ)^b * wave (p^b) t

theorem taper_correction (f : ℝ → ℝ) (a L : ℝ) (p b : ℕ) (hb : 0 < b) :
    log p * flatSpectrum a L (b*log p) - log p * taperSpectrum f a L (b*log p) =
      taperCorrection f a L p b := by
  have hn : (b:ℝ) ≠ 0 := (Nat.cast_pos.mpr hb).ne'
  unfold taperCorrection flatSpectrum taperSpectrum
  dsimp only
  rw [show 2*L*((b:ℝ)*log p/a)/b = 2*L/a*log p by
    rw [div_eq_iff hn]; ring]
  ring

theorem taper_primes (f : ℝ → ℝ) (α a t : ℝ) :
    shiftedPrimes α a t + fourierPrimes (flatSpectrum a (taperLambda α a)) a t -
      fourierPrimes (taperSpectrum f a (taperLambda α a)) a t =
      primePoly a (taperPrime f α a) t + taperPowers f α a t := by
  have h (p b : ℕ) (hb : 0 < b) :
      ((log p * flatSpectrum a (taperLambda α a) (b*log p) : ℝ):ℂ) /
          (√(p:ℝ) : ℂ)^b * wave (p^b) t -
      ((log p * taperSpectrum f a (taperLambda α a) (b*log p) : ℝ):ℂ) /
          (√(p:ℝ) : ℂ)^b * wave (p^b) t =
      (taperCorrection f a (taperLambda α a) p b : ℂ) / (√(p:ℝ) : ℂ)^b * wave (p^b) t := by
    rw [← sub_mul, ← sub_div, ← Complex.ofReal_sub, taper_correction f a _ _ _ hb]
  rw [add_sub_assoc,shiftedPrimes,primePoly,primePoly,powerTail,taperPowers,
    fourierPrimes,fourierPrimes,← sum_sub_distrib,← sum_add_distrib,← sum_add_distrib,
    ← sum_add_distrib]
  refine sum_congr rfl fun p _ => ?_
  have hn : 1 ∉ higherPowers a p := fun h =>
    (by decide : ¬ (2:ℕ) ≤ 1) (mem_Ico.mp (mem_filter.mp h).1).1
  rw [← sum_sub_distrib,sum_insert hn,h p 1 (by decide),pow_one,pow_one,add_add_add_comm]
  congr 1
  · unfold scaled explicitPrime taperPrime taperCoeff
    rw [add_div,add_mul]
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun b hb => ?_
    have hb₀ : 0 < b := lt_of_lt_of_le (by decide : 0 < (2:ℕ)) (mem_Ico.mp (mem_filter.mp hb).1).1
    rw [h p b hb₀,taperCoeff,add_div,add_mul]

end ShellAnalysis.V08
