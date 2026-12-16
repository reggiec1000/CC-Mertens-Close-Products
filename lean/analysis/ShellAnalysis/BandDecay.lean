import ShellAnalysis.BandGrowth

/-!
# Uniform logarithmic saving from the remaining character factors

Away from k = 1/2 the trivial upper bound on the log modulus suffices.
Near 1/2 the cutoff √P ≥ H/V⁵ saves V − O(log V) per remaining factor.
-/

noncomputable section
open Real

namespace ShellAnalysis.BandParams.Growth

variable {δ H J V a s : ℝ} {P ℓ : ℕ} (g : Growth δ H J V a)
include g

private theorem far_rate (hs : s ≤ 2) (hJ : log H = J)
    (hℓ : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1)
    (hk : J / a ≤ 1/2 - 5*V/J) :
    (s + 4*δ) * V ≤ (a/2 - log (((ℓ:ℝ)+1) * a)) * (J/a) := by
  have ha := g.posa
  have hj := g.posJ
  have hu : ((ℓ:ℝ)+1) * a ≤ H := by
    linarith only [g.small_count ℓ hℓ, mul_le_mul_of_nonneg_right g.hd' g.posH.le, g.posH]
  have hl := Real.log_le_log (by positivity) hu
  rw [hJ] at hl
  have hk' := mul_le_mul_of_nonneg_right hk hj.le
  rw [sub_mul, div_mul_cancel₀ _ hj.ne'] at hk'
  calc
    _ ≤ 5 * V := mul_le_mul_of_nonneg_right (by linarith only [hs, g.hd']) g.posV.le
    _ ≤ J/2 - J*(J/a) := by linarith only [hk']
    _ = (a/2 - J) * (J/a) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (sub_le_sub_left hl _) (by positivity)

private theorem near_rate (hJ : log H = J) (hV : log J = V)
    (hp : a = log (P:ℝ))
    (hℓ : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1)
    (hm : s < 1/2 → s + 6*δ ≤ 1/2)
    (hs' : J/a < 0.4 ∨ s < 1/2)
    (hk : 1/2 - 5*V/J < J/a) (hc : H/V^5 ≤ √(P:ℝ)) :
    (s + 4*δ) * V ≤ (a/2 - log (((ℓ:ℝ)+1) * a)) * (J/a) := by
  have ha := g.posa
  have hj := g.posJ
  have hv := g.posV
  have hh := g.posH
  have he : 1/2 - δ ≤ J/a := by
    have hδ : 5 * V / J ≤ δ := (div_le_iff₀ hj).mpr (by linarith only [g.thinJ, hv])
    linarith only [hδ, hk]
  have he' : 0.4 ≤ J/a := by linarith only [he, g.hd']
  have hm' := hm (hs'.resolve_left (not_lt.mpr he'))
  have ht : a/J ≤ 4 := by
    rw [div_le_iff₀ hj]
    linarith only [(le_div_iff₀ ha).mp he', hj]
  have hu : ((ℓ:ℝ)+1) * a ≤ 20 * (H * V / J) := by
    apply (g.count ℓ hℓ).trans
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 5 * (H * V / J) by positivity)]
  have hl := Real.log_le_log (by positivity) hu
  rw [log_mul (show (20:ℝ) ≠ 0 by norm_num) (by positivity), log_div (by positivity) hj.ne',
    log_mul hh.ne' hv.ne', hJ, hV] at hl
  have hc' := Real.log_le_log (by positivity) hc
  rw [log_div hh.ne' (by positivity), log_pow, log_sqrt (Nat.cast_nonneg P), ← hp, hJ] at hc'
  norm_num at hc'
  have hw : (1 - δ) * V ≤ a/2 - log (((ℓ:ℝ)+1) * a) := by
    linarith only [hl, hc', g.loss]
  have hx : 0 ≤ 1/2 - δ := by linarith only [g.hd']
  calc
    _ ≤ (1 - δ) * (1/2 - δ) * V := by
      apply mul_le_mul_of_nonneg_right _ hv.le
      nlinarith only [hm', g.hd, sq_nonneg δ]
    _ = ((1 - δ) * V) * (1/2 - δ) := by ring
    _ ≤ _ := mul_le_mul hw he hx (le_trans (mul_nonneg (by linarith only [g.hd']) hv.le) hw)

theorem decay (hs : 0 < s) (hs' : s ≤ 2)
    (hJ : log H = J) (hV : log J = V) (hp : a = log (P:ℝ))
    (hℓ : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1)
    (hm : s < 1/2 → s + 6*δ ≤ 1/2)
    (hk : J/a < 0.4 ∨ s < 1/2)
    (hcut : J/a ≤ 1/2 - 5*V/J ∨ H/V^5 ≤ √(P:ℝ))
    {n d : ℝ} (hn : (1-δ)*H ≤ n*a) (hD : d ≤ (s+δ) * (H * V / J)) :
    d ≤ n * (a/2 - log (((ℓ:ℝ)+1) * a)) := by
  have rate : (s + 4*δ) * V ≤ (a/2 - log (((ℓ:ℝ)+1) * a)) * (J/a) := by
    by_cases hu : J/a ≤ 1/2 - 5*V/J
    · exact g.far_rate hs' hJ hℓ hu
    · exact g.near_rate hJ hV hp hℓ hm hk (not_le.mp hu) (hcut.resolve_left hu)
  have ha := g.posa
  have hj := g.posJ
  have hv := g.posV
  have hh := g.posH
  have hd := g.hd
  have hb : s+δ ≤ (1-δ)*(s+4*δ) := by
    have h1 : s+4*δ ≤ 3 := by linarith only [hs', g.hd']
    linarith only [mul_le_mul_of_nonneg_left h1 hd.le]
  apply hD.trans
  rw [← mul_div_assoc, div_le_iff₀ hj]
  calc
    _ ≤ (1-δ)*(s+4*δ) * (H * V) := mul_le_mul_of_nonneg_right hb (by positivity)
    _ = ((1-δ)*H) * ((s+4*δ)*V) := by ring
    _ ≤ n*a * ((a/2 - log (((ℓ:ℝ)+1)*a)) * (J/a)) :=
      mul_le_mul hn rate (by positivity) ((mul_nonneg (by linarith only [g.hd']) hh.le).trans hn)
    _ = _ := by field_simp

end ShellAnalysis.BandParams.Growth
