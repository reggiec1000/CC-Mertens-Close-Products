import ShellAnalysis.StripMass
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Reciprocal prime mass on the bands in §§3–4, Paper 1 v0.8

The estimate covers arbitrary subsets of the band, including either
endpoint. Its proof uses Chebyshev's theta bound through strip_mass_bound.
-/

noncomputable section
namespace ShellAnalysis.V08
open Real

theorem critical_mass {ps : Finset ℕ} {a J : ℝ} (hJ : 20 ≤ J) (hJa : J ≤ a)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ exp (a*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp a) :
    ∑ p ∈ ps, 1 / (p:ℝ) ≤ 100/J := by
  have hJ₀ : 0 < J := by linarith
  have ha : 0 < a := hJ₀.trans_le hJa
  have he : 4/J ≤ 1/2 := (div_le_iff₀ hJ₀).mpr (by linarith)
  have hb : a/2 ≤ a*(1-4/J) := by
    linarith only [mul_le_mul_of_nonneg_left he ha.le]
  have hba : a*(1-4/J) ≤ a := by
    exact mul_le_of_le_one_right ha.le (sub_le_self _ (by positivity))
  have hs := strip_mass_bound a _ (by linarith) hb hba ps (by
    intro p h
    obtain ⟨hpr, hlo, hhi⟩ := hp p h
    have hpos : 0 < (p:ℝ) := Nat.cast_pos.mpr hpr.pos
    exact ⟨hpr, (le_log_iff_exp_le hpos).mpr hlo, (log_le_iff_le_exp hpos).mpr hhi⟩)
  have hc : 2 * exp 1 * log 4 ≤ 20 := by
    have hl : log 4 ≤ 3 := by
      linarith only [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)]
    linarith only [mul_le_mul_of_nonneg_left hl (exp_pos 1).le, exp_one_lt_three]
  have hw : 1 + (a - a*(1-4/J)) ≤ 5*a/J := by
    have h : 1 ≤ a/J := (one_le_div hJ₀).mpr hJa
    calc
      _ = 1 + 4*(a/J) := by ring
      _ ≤ a/J + 4*(a/J) := add_le_add h le_rfl
      _ = _ := by ring
  calc
    _ ≤ _ := hs
    _ ≤ 20 * (5*a/J) / a :=
      div_le_div_of_nonneg_right
        (mul_le_mul hc hw (by linarith only [hba]) (by norm_num)) ha.le
    _ = 100/J := by field_simp; ring

end ShellAnalysis.V08
