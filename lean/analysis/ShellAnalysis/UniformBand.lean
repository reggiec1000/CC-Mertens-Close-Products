import ShellAnalysis.BandBudget
import ShellAnalysis.BandParams
import ShellAnalysis.PrimeEstimates
import ShellAnalysis.Result

/-! Uniform construction in §3.4. The constant R is chosen before s, H and P.
The upper two alternatives model the ordinary and last ranges separately. -/
noncomputable section
namespace ShellAnalysis
open Real Filter

def BandSupply (H s R : ℝ) : Prop :=
  ∀ P : ℕ, 16 ≤ P →
    let a := log (P:ℝ)
    let J := log H
    let V := log J
    let k := J/a
    1/(2*√J) ≤ k → k ≤ 0.51 → (k < 0.4 ∨ s < 1/2) →
    (k ≤ 1/2-5*V/J ∨ H/V^5 ≤ √(P:ℝ)) →
    Nonempty (Band P ⌊(1+s*V/J)*H/a⌋₊ (exp H) R)

theorem uniform_band (h : SmoothedCharacterEstimate) :
    ∃ R : ℝ, 1 ≤ R ∧ ∀ s : ℝ, 0 < s → s ≤ 2 →
      ∀ᶠ H : ℝ in atTop, BandSupply H s R := by
  obtain ⟨C, hc, p⟩ := prime_estimates h
  refine ⟨BandSizes.uniformR C, hc.trans (BandSizes.uniformR_ge hc), ?_⟩
  intro s hs hs'
  filter_upwards [eventually_band_sizes s hs hs', eventually_gt_atTop (1:ℝ)] with H hw hh
  intro P hp
  dsimp only
  intro hlow hhi hm hcut
  obtain ⟨ℓ, v, D, d⟩ := hw P hp hlow hhi hm hcut
  have hp1 : 1 < (P:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have ha := log_pos hp1
  have hj := log_pos hh
  have pow : (P:ℝ)^(log H/log P) = H := by
    rw [rpow_def_of_pos (zero_lt_one.trans hp1), mul_div_cancel₀ _ ha.ne',
      exp_log (zero_lt_one.trans hh)]
  obtain ⟨q⟩ := p P ℓ _ _ hp (div_nonneg hj.le ha.le) hhi pow
  exact ⟨d.toBand hc (by linarith) pow q⟩

end ShellAnalysis
