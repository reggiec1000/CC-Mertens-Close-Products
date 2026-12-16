import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform growth estimates for the band parameters

The tolerance δ is fixed before H grows. All subsequent estimates are
uniform for J ≤ a ≤ 2J√J. Write W = HV/J for the excess in log length.
-/

noncomputable section
open Real Filter Asymptotics

namespace ShellAnalysis.BandParams

structure Growth (δ H J V a : ℝ) : Prop where
  hd : 0 < δ
  hd' : δ ≤ 1/10
  hH : 1 ≤ H
  hJ : 1 ≤ J
  hV : 1 ≤ V
  low : J ≤ a
  high : a ≤ 2 * J * √J
  size : 2 * a^2 ≤ H
  thin : 100 * V ≤ δ * √J
  loss : log 20 + 6 * log V ≤ δ * V

variable {δ H J V a : ℝ}

theorem eventual_growth (hd : 0 < δ) (hd' : δ ≤ 1/10) :
    ∀ᶠ H : ℝ in atTop, ∀ a : ℝ, 0 < a →
      1 / (2 * √(log H)) ≤ log H / a → log H / a ≤ 0.51 →
      Growth δ H (log H) (log (log H)) a := by
  have ht : Tendsto (fun H : ℝ => log (log H)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have h₁ := (isLittleO_log_rpow_rpow_atTop 3 (show (0:ℝ) < 1 by norm_num)).bound
    (show (0:ℝ) < 1/8 by norm_num)
  have h₂ := tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/2 by norm_num)).bound
      (show 0 < δ/100 by positivity))
  have h₃ := ht.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).bound
      (show 0 < δ/12 by positivity))
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually_ge_atTop 1,
    ht.eventually_ge_atTop 1, ht.eventually_ge_atTop (2 * log 20 / δ), h₁, h₂, h₃]
      with H hH hJ hV h₀ h₁ h₂ h₃
  intro a ha hk hk'
  have hJ0 : 0 < log H := zero_lt_one.trans_le hJ
  have hV0 : 0 < log (log H) := zero_lt_one.trans_le hV
  have hh : a ≤ 2 * log H * √(log H) := by
    rw [div_le_div_iff₀ (by positivity) ha] at hk
    linarith only [hk]
  refine ⟨hd, hd', hH, hJ, hV, ?_, hh, ?_, ?_, ?_⟩
  · linarith only [(div_le_iff₀ ha).mp hk', ha]
  · have h₁' : (log H)^3 ≤ 1/8 * H := by
      simpa only [show (3:ℝ) = (↑(3:ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_one,
        Real.norm_of_nonneg (show 0 ≤ log H ^ (3:ℕ) by positivity),
        Real.norm_of_nonneg (zero_le_one.trans hH)] using h₁
    calc
      2*a^2 ≤ 2*(2 * log H * √(log H))^2 := by gcongr
      _ = 8*(log H)^3 := by rw [mul_pow, sq_sqrt hJ0.le]; ring
      _ ≤ H := by linarith only [h₁']
  · have h₂' : log (log H) ≤ δ/100 * √(log H) := by
      simpa only [Real.rpow_one, ← Real.sqrt_eq_rpow, Real.norm_of_nonneg hV0.le,
        Real.norm_of_nonneg (Real.sqrt_nonneg _)] using h₂
    linarith only [h₂']
  · have h₃' : log (log (log H)) ≤ δ/12 * log (log H) := by
      simpa only [Real.rpow_one, Real.norm_of_nonneg (log_nonneg hV),
        Real.norm_of_nonneg hV0.le] using h₃
    linarith only [h₃', (div_le_iff₀ hd).mp h₀]

namespace Growth

variable (g : Growth δ H J V a)
include g

theorem posH : 0 < H := zero_lt_one.trans_le g.hH
theorem posJ : 0 < J := zero_lt_one.trans_le g.hJ
theorem posV : 0 < V := zero_lt_one.trans_le g.hV
theorem posa : 0 < a := g.posJ.trans_le g.low

theorem thinJ : 100 * V ≤ δ * J := by
  apply g.thin.trans
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_iff.mpr
    ⟨g.posJ.le, by nlinarith only [g.hJ]⟩) g.hd.le

theorem large : 100 ≤ δ * a := by
  linarith only [g.hV, g.thinJ, mul_le_mul_of_nonneg_left g.low g.hd.le]

theorem pad : 100 * a ≤ δ * H := by
  linarith only [mul_le_mul_of_nonneg_right g.large g.posa.le,
    mul_le_mul_of_nonneg_left g.size g.hd.le, mul_pos g.hd g.posH]

theorem small_budget : 100 * (H * V / J) ≤ δ * H := by
  rw [← mul_div_assoc, div_le_iff₀ g.posJ]
  linarith only [mul_le_mul_of_nonneg_left g.thinJ g.posH.le]

theorem budget_one : 1 ≤ δ * (H * V / J) := by
  have hh : J^2 ≤ H :=
    (pow_le_pow_left₀ g.posJ.le g.low 2).trans (by linarith only [g.size, g.posH])
  have hj : J ≤ H * V / J := by
    rw [le_div_iff₀ g.posJ, ← sq]
    exact hh.trans (le_mul_of_one_le_right g.posH.le g.hV)
  linarith only [g.hV, g.thinJ, mul_le_mul_of_nonneg_left hj g.hd.le]

theorem count (ℓ : ℕ) (hℓ : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1) :
    ((ℓ:ℝ) + 1) * a ≤ 5 * (H * V / J) * (a/J) := by
  have hh : J^2 ≤ H :=
    (pow_le_pow_left₀ g.posJ.le g.low 2).trans (by linarith only [g.size, g.posH])
  have hj : J ≤ H * V / J := by
    rw [le_div_iff₀ g.posJ, ← sq]
    exact hh.trans (le_mul_of_one_le_right g.posH.le g.hV)
  have he : (ℓ:ℝ) + 1 ≤ 5 * (H * V / J) / J := by
    linarith only [hℓ, (le_div_iff₀ g.posJ).mpr (show 1 * J ≤ H * V / J by simpa using hj),
      show 3 * (H * V / J) / J = 3 * ((H * V / J) / J) by ring,
      show 5 * (H * V / J) / J = 5 * ((H * V / J) / J) by ring]
  apply (mul_le_mul_of_nonneg_right he g.posa.le).trans_eq
  ring

theorem small_count (ℓ : ℕ) (hℓ : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1) :
    10 * (((ℓ:ℝ) + 1) * a) ≤ δ * H := by
  have h := g.count ℓ hℓ
  have hj := g.posJ
  have hv := g.posV
  have hh := g.posH
  have hx : a/J ≤ 2 * √J := by
    rw [div_le_iff₀ hj]
    linarith only [g.high]
  calc
    _ ≤ 10 * (5 * (H * V / J) * (2 * √J)) :=
      mul_le_mul_of_nonneg_left (h.trans
        (mul_le_mul_of_nonneg_left hx (by positivity))) (by norm_num)
    _ = (H * √J / J) * (100 * V) := by ring
    _ ≤ (H * √J / J) * (δ * √J) :=
      mul_le_mul_of_nonneg_left g.thin (by positivity)
    _ = δ * H := by
      rw [show H * √J / J * (δ * √J) = δ * H * (√J)^2 / J by ring, sq_sqrt hj.le,
        mul_div_cancel_right₀ _ hj.ne']

end Growth
end ShellAnalysis.BandParams
