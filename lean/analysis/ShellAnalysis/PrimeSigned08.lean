import ShellAnalysis.Coefficient

/-! # Paper 1, §6. Signed version of the edge coefficient identity

The sign must be kept until the correction from §7 has been added. -/
noncomputable section
namespace ShellAnalysis.V08
open Real

theorem prime_signed {α a : ℝ} {p : ℕ} (ha : 0 < a)
    (hp : p.Prime) (hz : log p ≤ a) :
    explicitCoeff α a p 1 = (-(∑' j : ℕ, coeffTerm (α*a) (log p/a) j) : ℝ) := by
  let b : ℕ := 1
  have hb : 1 ≤ b := le_rfl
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
      have hz₀' : z ≤ a := by simpa [z,b] using hz
      linarith only [hz₀',ha,mul_nonneg (Nat.cast_nonneg (α := ℝ) j) ha.le]
    have hd' : 0 < (j:ℝ)+2-z/a := by
      have hz' : z ≤ a := by simpa [z,b] using hz
      linarith [(div_le_one ha).mpr hz', Nat.cast_nonneg (α := ℝ) j]
    rw [coeffTerm, h₁, h₂, exp_add, exp_add]
    unfold F
    field_simp
    unfold z
    ring
  have hzb : z = log p := by simp [z,b]
  simp only [b,Nat.cast_one,neg_one_mul,hzb] at ht
  rw [ht,neg_neg]
  unfold explicitCoeff
  simp only [Nat.cast_one,one_mul]
  unfold F
  simp only [hzb]

end ShellAnalysis.V08
