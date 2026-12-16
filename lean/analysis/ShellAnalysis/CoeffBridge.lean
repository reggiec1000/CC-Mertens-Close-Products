import ShellAnalysis.MajorantData
import ShellAnalysis.CoeffTerm

/-! Normalization of the coefficient in Lemma 2.1.
With v = αa and y = b log p / a, the attenuation p^(-αb)
combines with each of the two exponential terms in the series. -/

noncomputable section
namespace ShellAnalysis
open Real

theorem explicitCoeff_norm {α a : ℝ} {p b : ℕ} (_hα : 0 < α) (ha : 0 < a)
    (hp : p.Prime) (hb : 1 ≤ b) (hz : (b:ℝ)*log p ≤ a) :
    let y := (b:ℝ)*log p/a
    ‖explicitCoeff α a p b‖ = |∑' j : ℕ, coeffTerm (α*a) y j| / b := by
  let z := (b:ℝ)*log p
  let F (j : ℕ) := ((j:ℝ)+1) * (exp (-(j:ℝ)*α*a) / (z+j*a) -
      exp (2*α*z-((j:ℝ)+2)*α*a) / (((j:ℝ)+2)*a-z))
  have hb' : 0 < (b:ℝ) := Nat.cast_pos.mpr hb
  have hl := log_pos (Nat.one_lt_cast.mpr hp.one_lt : (1:ℝ) < p)
  have hz₀ : 0 < z := mul_pos hb' hl
  have ht : (∑' j : ℕ, coeffTerm (α*a) (z/a) j) =
      -(b:ℝ) * (-log p * exp (-α*z) * ∑' j : ℕ, F j) := by
    rw [← mul_assoc, ← tsum_mul_left]
    apply tsum_congr
    intro j
    have h₁ : -(α*a)*((j:ℝ)+z/a) = -α*z + -(j:ℝ)*α*a := by field_simp; ring
    have h₂ : -(α*a)*((j:ℝ)+2-z/a) = -α*z + (2*α*z-((j:ℝ)+2)*α*a) := by
      field_simp
      ring
    have hd : 0 < ((j:ℝ)+2)*a-z := by
      change z ≤ a at hz
      linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
    have hd' : 0 < (j:ℝ)+2-z/a := by
      linarith [(div_le_one ha).mpr hz, Nat.cast_nonneg (α := ℝ) j]
    rw [coeffTerm, h₁, h₂, exp_add, exp_add]
    unfold F
    field_simp
    unfold z
    ring
  change ‖(((-log p * exp (-α*z) * ∑' j : ℕ, F j : ℝ)) : ℂ)‖ =
    |∑' j : ℕ, coeffTerm (α*a) (z/a) j| / b
  rw [ht, Complex.norm_real, Real.norm_eq_abs, abs_mul (-(b:ℝ)), abs_neg, abs_of_pos hb',
    mul_div_cancel_left₀ _ hb'.ne']

end ShellAnalysis
