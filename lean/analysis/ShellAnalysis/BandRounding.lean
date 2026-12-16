import ShellAnalysis.BandGrowth

/-!
# Rounded choices of the order, divisor length, short power and distance

Take ℓ = ⌈3HV/J²⌉ and choose the longest v for which (2P)^v ≤ (P/2)^ℓ.
This uses Q = P^ℓ and avoids rounding Q separately. Only the original
moment order r matters to the statement.
-/

noncomputable section
open Real

namespace ShellAnalysis.BandParams

structure Choice (δ H J V a s : ℝ) (r ℓ v D : ℕ) : Prop extends Growth δ H J V a where
  hs : 0 < s
  hs' : s ≤ 2
  rLow : H - a ≤ (r:ℝ)*a
  rHigh : (r:ℝ)*a ≤ H + s * (H * V / J)
  lLow : 3 * (H * V / J) ≤ (ℓ:ℝ) * J
  lHigh : (ℓ:ℝ) ≤ 3 * (H * V / J) / J + 1
  vle : v ≤ ℓ
  cut : (ℓ:ℝ) * log 2 + v * (log 2 + a) ≤ ℓ * a
  slack : ((ℓ:ℝ)-v) * a ≤ 2 * ℓ + a + 1
  dPos : 1 ≤ D
  dLow : s * (H * V / J) ≤ log (D:ℝ)
  dHigh : log (D:ℝ) ≤ (s+δ) * (H * V / J)

variable {δ H J V a s : ℝ} {r ℓ v D : ℕ}

theorem log_two_le : log 2 ≤ 1 := by
  linarith only [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)]

theorem Growth.choose (g : Growth δ H J V a) (hs : 0 < s) (hs' : s ≤ 2) :
    ∃ ℓ v D : ℕ, Choice δ H J V a s ⌊(1+s*V/J)*H/a⌋₊ ℓ v D := by
  let W := H * V / J
  let ℓ := ⌈3 * W / J⌉₊
  let v := ⌊ℓ * (a - log 2) / (a + log 2)⌋₊
  let D := ⌈exp (s * W)⌉₊
  have hh := g.posH
  have hv := g.posV
  have hj := g.posJ
  have ha := g.posa
  have hw : 0 < W := by unfold W; positivity
  have ht : 0 ≤ log 2 := Real.log_nonneg (by norm_num)
  have hu : 0 ≤ a - log 2 := sub_nonneg.mpr (log_two_le.trans (g.hJ.trans g.low))
  have hq : 0 < a + log 2 := by positivity
  have hℓ : 3 * W / J ≤ (ℓ:ℝ) := Nat.le_ceil _
  have hvf : (v:ℝ) ≤ ℓ * (a - log 2) / (a + log 2) := Nat.floor_le (by positivity)
  have hvel : v ≤ ℓ := by
    apply Nat.cast_le (α := ℝ) |>.mp
    apply hvf.trans
    rw [div_le_iff₀ hq]
    exact mul_le_mul_of_nonneg_left (by linarith only [ht]) (by positivity)
  have hd : exp (s * W) ≤ (D:ℝ) := Nat.le_ceil _
  have hd1 := one_le_exp (mul_pos hs hw).le
  have heq : (1+s*V/J)*H = H + s*W := by unfold W; ring
  refine ⟨ℓ, v, D, g, hs, hs', ?_, ?_, (div_le_iff₀ hj).mp hℓ,
    (Nat.ceil_lt_add_one (show 0 ≤ 3 * W / J by positivity)).le, hvel, ?_, ?_,
    Nat.one_le_cast.mp (hd1.trans hd), ?_, ?_⟩
  · have hl := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one ((1+s*V/J)*H/a))
    linarith only [hl, heq, mul_pos hs hw]
  · rw [heq]
    exact (le_div_iff₀ ha).mp (Nat.floor_le (by change 0 ≤ (H + s*W)/a; positivity))
  · linarith only [(le_div_iff₀ hq).mp hvf]
  · have hlow : (ℓ:ℝ) * (a - log 2) < (v+1 : ℝ) * (a + log 2) :=
      (div_lt_iff₀ hq).mp (Nat.lt_floor_add_one _)
    have hvℓ : (v:ℝ) ≤ ℓ := Nat.cast_le.mpr hvel
    linarith only [hlow, hvℓ, log_two_le,
      mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) ℓ),
      mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) v)]
  · simpa only [log_exp] using Real.log_le_log (exp_pos _) hd
  · have hd' : (D:ℝ) ≤ 2 * exp (s * W) := by
      have hceil : (D:ℝ) < exp (s * W) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
      linarith only [hceil, hd1]
    have hl := Real.log_le_log ((exp_pos _).trans_le hd) hd'
    rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at hl
    change log (D:ℝ) ≤ (s+δ)*W
    linarith only [hl, log_two_le, show 1 ≤ δ * W from g.budget_one]

namespace Choice

variable (q : Choice δ H J V a s r ℓ v D)
include q

theorem order : H ≤ 2 * ((r:ℝ) * a) := by
  linarith only [q.rLow, q.toGrowth.pad,
    mul_le_mul_of_nonneg_right q.hd' q.toGrowth.posH.le, q.toGrowth.posH]

theorem a_le : a ≤ (r:ℝ) := by
  apply le_of_mul_le_mul_right _ q.toGrowth.posa
  linarith only [q.order, q.size]

theorem ell_small : 10 * ((ℓ:ℝ) * a) ≤ δ * H := by
  linarith only [q.toGrowth.small_count ℓ q.lHigh, q.toGrowth.posa]

theorem ell_le : ℓ ≤ r := by
  apply Nat.cast_le (α := ℝ) |>.mp
  apply le_of_mul_le_mul_right _ q.toGrowth.posa
  linarith only [q.ell_small, q.order,
    mul_le_mul_of_nonneg_right q.hd' q.toGrowth.posH.le, q.toGrowth.posH]

theorem short_order : (v:ℝ) ≤ H/a := by
  apply le_trans (Nat.cast_le.mpr q.vle)
  rw [le_div_iff₀ q.toGrowth.posa]
  linarith only [q.ell_small, mul_le_mul_of_nonneg_right q.hd' q.toGrowth.posH.le, q.toGrowth.posH]

theorem principal : log (D:ℝ) ≤ (ℓ:ℝ)*J := by
  have hj := q.toGrowth.posJ
  have hv := q.toGrowth.posV
  have hh := q.toGrowth.posH
  exact q.dHigh.trans ((mul_le_mul_of_nonneg_right
    (show s+δ ≤ 3 by linarith only [q.hs', q.hd']) (by positivity)).trans q.lLow)

/-- The bound also holds for j log 2 + log D whenever j ≤ r. -/
theorem cancel_cost : 10 * ((r:ℝ) * log 2 + log (D:ℝ)) ≤ δ * H := by
  have g := q.toGrowth
  have hv := g.posV
  have hj := g.posJ
  have hh := g.posH
  have hw : 0 ≤ H*V/J := by positivity
  have hd : log (D:ℝ) ≤ 3 * (H*V/J) :=
    q.dHigh.trans (mul_le_mul_of_nonneg_right (by linarith only [q.hs', g.hd']) hw)
  have hr : (r:ℝ)*a ≤ 2*H := by
    linarith only [q.rHigh, mul_le_mul_of_nonneg_right q.hs' hw,
      g.small_budget, mul_le_mul_of_nonneg_right g.hd' hh.le, hh]
  have hr' : 100 * (r:ℝ) ≤ 2 * (δ*H) := by
    linarith only [mul_le_mul_of_nonneg_left g.large (Nat.cast_nonneg (α := ℝ) r),
      mul_le_mul_of_nonneg_left hr g.hd.le]
  linarith only [hr', hd, g.small_budget, mul_pos g.hd hh,
    mul_le_mul_of_nonneg_left log_two_le (Nat.cast_nonneg (α := ℝ) r)]

/-- Even after cancellation and removing the short power on both sides,
the surviving log length is at least (1−δ)H. -/
theorem room : (1-δ)*H ≤ (r:ℝ)*a - ((r:ℝ)*log 2 + log (D:ℝ)) - 2*((ℓ:ℝ)*a) := by
  linarith only [q.rLow, q.cancel_cost, q.ell_small, q.toGrowth.pad,
    mul_pos q.hd q.toGrowth.posH]

end Choice
end ShellAnalysis.BandParams
