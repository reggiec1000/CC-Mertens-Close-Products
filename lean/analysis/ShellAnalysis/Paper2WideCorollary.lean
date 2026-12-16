import ShellAnalysis.Paper2WideDivisor
import ShellAnalysis.Paper2WideLower
import ShellAnalysis.Paper2WideUpper
import ShellAnalysis.Paper2WideRange

/-! # Paper 2, Corollary 3 on every compact interval above one

Fix the exponent margin before using the divisor-closed estimate.
The same positive saving then applies to every cutoff in the interval
and to every subset of the smooth numbers. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V08

theorem corollary3_full (hb : Bourgain) {l u : ℝ} (hl : 1 < l) (hlu : l ≤ u) :
    ∃ σ : ℝ, 0 < σ ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 0 < P →
      l ≤ log P / log (log X) → log P / log (log X) ≤ u →
      ∀ A : Finset ℕ, (∀ n ∈ A, SmoothTo X P n) →
        V07.energy A ≤ (psi X P:ℝ)^3 * X^(-σ) := by
  obtain ⟨t,ht,ht',hrange⟩ := smooth_range_wide hl hlu
  obtain ⟨η,ρ,hη,hρ,hDiv⟩ := divisor_closed_uniform hb ht ht'
  let δ := min η (ρ/6)
  have hd : 0 < δ := by unfold δ; positivity
  have hdη : δ ≤ η := min_le_left _ _
  have hdρ : δ ≤ ρ/6 := min_le_right _ _
  refine ⟨ρ/2,by positivity,?_⟩
  filter_upwards [hDiv,hrange η hη,smooth_lower_wide hl hlu hd,smooth_upper_wide hl hlu hd,
    eventually_ge_atTop (1:ℝ)] with X hD hR hL hU hX
  intro P hp hlow hhigh A hA
  have hX₀ := zero_lt_one.trans_le hX
  let α := 1-log (log X)/log P
  obtain ⟨hp',hsmall,hal,hau⟩ := hR P hp hlow hhigh
  have hlo := hL P hp' hlow hhigh
  have hup := hU P hp' hlow hhigh
  have hE : V07.energy A ≤ X ^ (3*α-ρ) := by
    apply hD α hal hau (smoothNumbers X P) A
    · intro n hn
      exact ⟨(mem_smoothNumbers.mp hn).1,(mem_smoothNumbers.mp hn).2.1⟩
    · intro n hn d hd
      exact mem_smoothNumbers.mpr (smooth_closed (mem_smoothNumbers.mp hn) hd)
    · intro U h₁ h₂
      rw [smooth_filter h₂]
      exact (hup U h₁ h₂).trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hX hdη) (by positivity))
    · exact fun n hn => mem_smoothNumbers.mpr (hA n hn)
    · exact fun n hn ht => smooth_divisor_near_sqrt hX hsmall (hA n hn) ht
  refine hE.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Real.rpow_nonneg hX₀.le _) hlo 3) (Real.rpow_nonneg hX₀.le _)))
  rw [← Real.rpow_mul_natCast hX₀.le, ← Real.rpow_add hX₀]
  apply Real.rpow_le_rpow_of_exponent_le hX
  change 3*α-ρ ≤ (α-δ)*(↑(3:ℕ):ℝ) + -(ρ/2)
  push_cast
  linarith only [hdρ]

end ShellAnalysis.Paper2
