import ShellAnalysis.PrimeSigned08
import ShellAnalysis.PrimeCoeffSeries08
import ShellAnalysis.PrimeScalar08
import ShellAnalysis.PrimeWindow08

/-! # Paper 1, §§6–7. The profile of the actual corrected coefficients

This includes the right endpoint y = 1. The error tends to zero
uniformly on every fixed bounded interval in the edge coordinate. -/
noncomputable section
namespace ShellAnalysis.V08.PrimeWindow
open Real Filter Set

variable {l u : ℝ}

def profile (z : ℝ) := 4*(gammaG z)^2

theorem profile_continuous : Continuous profile := by
  unfold profile gammaG gammaQuintic
  fun_prop

theorem corrected_square {i : PrimeWindow l u} {p : ℕ} (hp : p ∈ i.primes)
    (ha : 0 < i.a) (hL : 2 ≤ i.L) :
    ‖gammaPrime i.H i.m i.Y p‖^2 =
      (-(∑' j : ℕ, coeffTerm ((1/i.Y)*i.a) (log p/i.a) j) +
        (-(2*(i.L-2)*(log p/i.a))) *
          (taperAuto (gammaTaper i.U) (log p/i.a) - (1-log p/i.a)))^2 := by
  obtain ⟨hpr,hup⟩ := mem_primeCutoff.mp hp
  have hz := (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hup
  have hlam : taperLambda (1/i.Y) i.a = i.L-2 := max_eq_right (sub_nonneg.mpr hL)
  change ‖taperCoeff (gammaTaper i.U) (1/i.Y) i.a p 1‖^2 = _
  rw [taperCoeff,prime_signed ha hpr hz,← Complex.ofReal_add,Complex.norm_real,
    Real.norm_eq_abs,sq_abs,hlam]
  simp only [taperCorrection,Nat.cast_one,one_mul,div_one]

theorem profile_bound {C : ℝ} (hc : 0 < C)
    (hseries : ∀ v y : ℝ, 0 < v → v ≤ 1/2 → 1/2 ≤ y → y ≤ 1 →
      |(∑' j : ℕ, coeffTerm v y j) - 2*y*(1-y)*log (1/v)| ≤ C*(1-y))
    {d r s : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hr : 0 ≤ r)
    {i : PrimeWindow l u} (hi : i.Range d (max (2*s) ((s+2)/d)))
    {p : ℕ} (hp : p ∈ band r s i) :
    1/2 ≤ log p/i.a ∧
      |‖gammaPrime i.H i.m i.Y p‖^2 - log p/i.a * profile (i.w p)| ≤ primeSquareError C s*d := by
  obtain ⟨hpr,hlo,hhi⟩ := Finset.mem_filter.mp hp
  have hw := hr.trans hlo
  have hs := hw.trans_lt hhi
  have hu : 0 < i.U := by linarith only [hi.ten]
  have ha : 0 < i.a := by linarith only [hi.width]
  have hY := hi.pos
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hi.large
  have hw' : 2*i.w p ≤ i.U := by linarith only [hhi,h₁]
  have heq : i.w p/i.U = 1-log p/i.a := mul_div_cancel_left₀ _ hu.ne'
  have hy : 1/2 ≤ log p/i.a := by
    linarith only [(div_le_iff₀ hu).mpr (show i.w p ≤ 1/2*i.U by linarith only [hw']),heq]
  have hy' : log p/i.a ≤ 1 := by linarith only [div_nonneg hw hu.le,heq]
  have hbig := (div_le_iff₀ hd).mp h₂
  have hclose : i.w p/i.U ≤ d := (div_le_iff₀ hu).mpr (by linarith only [hbig,hhi])
  have hg : 0 ≤ gammaG (i.w p) ∧ gammaG (i.w p) ≤ s := by
    rcases hw.eq_or_lt with he | h
    · rw [← he]
      norm_num [gammaG,gammaQuintic]
      exact hs.le
    · obtain ⟨h,h'⟩ := gamma_convolution_bounds h
      exact ⟨h.le,h'.trans hhi.le⟩
  have hA := (taper_edge_error hi.ten hw hw').trans
    (show 40*i.w p/i.U ≤ 40*d by rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left hclose (by norm_num))
  rw [heq,sub_sub_cancel] at hA
  refine ⟨hy,?_⟩
  rw [corrected_square hpr ha (by linarith only [hi.ten,hi.low])]
  exact prime_square_scalar hc hi.ten hd hd' (by linarith only [hs,hbig]) hi.low hi.high
    hy hy' (heq ▸ hclose) hg.1 hg.2 hA
    (hseries _ _ (by positivity) hi.small hy hy')

end ShellAnalysis.V08.PrimeWindow
