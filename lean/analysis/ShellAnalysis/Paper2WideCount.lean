import ShellAnalysis.Paper2WideLower
import ShellAnalysis.Paper2WideUpper
import ShellAnalysis.Paper2WideRankin
import ShellAnalysis.Paper2WideRange

/-! # Paper 2, Lemma 2.4. Power ranges and weighted smooth sums

The comparison exponent α may differ slightly from 1−log log X/log P.
This allows both a uniform version on a compact interval and a limit
with fixed α. The same Euler product pays for the count and the weight.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V08 ShellAnalysis.CloseProducts

private theorem wide_rankin_compare {X P C α b s : ℝ}
    (hx : 1 ≤ X) (hp : 1 < P) (hc : 1 ≤ C) (hb : 0 < b) (hs : 0 < s)
    (hs' : s ≤ α+2*b)
    (hcost : Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank s) ≤ X^b) :
    (∀ U : ℝ, 1 ≤ U → U ≤ X^C → (psi U P:ℝ) ≤ U^α*X^((2*C+1)*b)) ∧
      (∑ n ∈ smoothNumbers (X^C) P, (n:ℝ)^(-α)) ≤ X^((2*C+1)*b) := by
  have hx₀ := zero_lt_one.trans_le hx
  have hxc := one_le_rpow hx (zero_le_one.trans hc)
  have heq : (X^C)^(2*b) * X^b = X^((2*C+1)*b) := by
    rw [← rpow_mul hx₀.le,← rpow_add hx₀]
    congr 1
    ring
  rw [← heq]
  constructor
  · intro U hu hU
    have hu₀ := zero_lt_one.trans_le hu
    refine (psi_rankin hs hp.le hu).trans ?_
    rw [← mul_assoc]
    refine mul_le_mul ?_ hcost (by
      exact (Finset.sum_nonneg fun _ _ => by positivity).trans (smooth_weight_rankin hs hp.le hu)) (by positivity)
    refine (rpow_le_rpow_of_exponent_le hu hs').trans ?_
    rw [rpow_add hu₀]
    exact mul_le_mul_of_nonneg_left (rpow_le_rpow hu₀.le hU (by positivity)) (by positivity)
  · have hW := (smooth_weight_rankin hs hp.le hxc).trans hcost
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity : 0 ≤ (X^C)^(2*b)))
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro n hn
    obtain ⟨hn₁,hN,_⟩ := mem_smoothNumbers.mp hn
    have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn₁
    have hn₀ := zero_lt_one.trans_le hn'
    refine (rpow_le_rpow_of_exponent_le hn' (show -α ≤ 2*b + -s by linarith only [hs'])).trans ?_
    rw [rpow_add hn₀]
    exact mul_le_mul_of_nonneg_right (rpow_le_rpow hn₀.le hN (by positivity)) (by positivity)

/-- One choice of exponent tolerance, valid for every cutoff in the given
compact range and every positive U between 1 and X^C. -/
theorem smooth_count_near {l u C ε : ℝ} (hl : 1 < l) (hlu : l ≤ u)
    (hc : 1 ≤ C) (he : 0 < ε) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      l ≤ log P / log (log X) → log P / log (log X) ≤ u →
      ∀ α : ℝ, |α-(1-log (log X)/log P)| ≤ b →
      X^(α-ε) ≤ (psi X P:ℝ) ∧ (psi X P:ℝ) ≤ X^(α+ε) ∧
      (∀ U : ℝ, 1 ≤ U → U ≤ X^C → (psi U P:ℝ) ≤ U^α*X^ε) ∧
      (∑ n ∈ smoothNumbers (X^C) P, (n:ℝ)^(-α)) ≤ X^ε := by
  have hc₀ := zero_lt_one.trans_le hc
  let b := ε/(2*C+1)
  have hb : 0 < b := by unfold b; positivity
  have heq : (2*C+1)*b = ε := mul_div_cancel₀ _ (by positivity : 2*C+1 ≠ 0)
  have hb' : 2*b ≤ ε := by linarith only [heq,hb,mul_le_mul_of_nonneg_right hc hb.le]
  obtain ⟨δ,hd,hdb,hcost⟩ := smooth_euler_wide hl hlu hb
  obtain ⟨t,ht,_,hmargin⟩ := smooth_range_wide hl hlu
  refine ⟨b,hb,?_⟩
  filter_upwards [smooth_lower_wide hl hlu hb,hcost,hmargin 1 zero_lt_one,
    eventually_ge_atTop (1:ℝ)] with X hL hE hM hx
  intro P hp h₁ h₂ α hα
  have hpos := ht.trans_le (hM P (zero_lt_one.trans hp) h₁ h₂).2.2.1
  obtain ⟨hlo,hhi⟩ := abs_le.mp hα
  have h := wide_rankin_compare (α := α) hx hp hc hb (add_pos hpos hd)
    (by linarith only [hlo,hdb]) (hE P hp h₁ h₂)
  rw [heq] at h
  refine ⟨(rpow_le_rpow_of_exponent_le hx (by linarith only [hhi,hb'])).trans
    (hL P hp h₁ h₂),?_,h⟩
  rw [rpow_add (zero_lt_one.trans_le hx)]
  exact h.1 X hx ((rpow_one X).symm.le.trans (rpow_le_rpow_of_exponent_le hx hc))

end ShellAnalysis.Paper2
