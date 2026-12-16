import ShellAnalysis.ShiftScale08

/-! # Paper 1, §6.3. Factorial budget away from the edge

Use the order ⌊m(1+j/U)⌋ for the strip starting at j, with U=log m.
The extra order pays at least mj/2 after rounding. A fixed lower
cutoff on j absorbs the logarithm of the eighth power of j+1 from
the variance and the threshold, as well as the fixed constants. -/
namespace ShellAnalysis.V08
open Real Filter

private theorem short_factor_scale {ρ C : ℝ} (hr : 0 < ρ) (hc : 0 < C) :
    ∀ᶠ j : ℝ in atTop, 32*C/ρ^2*(j+1)^8 ≤ exp (j/8) := by
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (shift_log_cost (by norm_num : (0:ℝ) < 1/2))
  filter_upwards [eventually_ge_atTop J,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (32*log (32*C/ρ^2))] with j hj hj₁ hK
  have hj₀ := zero_lt_one.trans_le hj₁
  rw [← log_le_iff_le_exp (by positivity),log_mul (by positivity) (by positivity),log_pow]
  push_cast
  linarith only [hK,hj₁,hJ (j+1) (by linarith only [hj])]

private theorem short_factor_order {m U j : ℝ} (hm : 0 < m) (hu : 10 ≤ U)
    (hm' : 2*U ≤ m) (hj : 1 ≤ j) (hj' : 2*j ≤ U) :
    let r := ⌊m*(1+j/U)⌋₊
    m ≤ (r:ℝ) ∧ (r:ℝ) ≤ 2*m ∧ m*U + m*j/2 ≤ (r:ℝ)*U := by
  intro r
  have hu₀ : 0 < U := by linarith only [hu]
  have hj₀ := zero_lt_one.trans_le hj
  have hlo : m*(1+j/U) ≤ (r:ℝ)+1 := (Nat.lt_floor_add_one _).le
  have hgain : m*U + m*j/2 ≤ (r:ℝ)*U := by
    have h := mul_le_mul_of_nonneg_right hlo hu₀.le
    rw [show m*(1+j/U)*U = m*U+m*j by field_simp] at h
    linarith only [h,hm',le_mul_of_one_le_right hm.le hj]
  refine ⟨le_of_mul_le_mul_right ((le_add_of_nonneg_right (by positivity)).trans hgain) hu₀,
    (Nat.floor_le (by positivity : 0 ≤ m*(1+j/U))).trans ?_,hgain⟩
  rw [mul_comm (2:ℝ)]
  exact mul_le_mul_of_nonneg_left
    (by linarith only [(div_le_one hu₀).mpr (show j ≤ U by linarith only [hj',hj₀])]) hm.le

private theorem short_factor_ratio {m U j ρ C X r : ℝ} (hm : 0 < m)
    (hU : U = log m) (hu : 0 < U) (hj : 0 < j)
    (hr : 0 < ρ) (hc : 0 < C) (hx : 0 ≤ X) (hx' : X ≤ C*(j+1)^4/U)
    (hscale : 32*C/ρ^2*(j+1)^8 ≤ exp (j/8)) (hr' : r ≤ 2*m) :
    r*X/(ρ*m/(4*(j+1)^2))^2 ≤ exp (j/8-U-log U) := by
  calc
    _ ≤ 2*m*(C*(j+1)^4/U)/(ρ*m/(4*(j+1)^2))^2 :=
      div_le_div_of_nonneg_right (mul_le_mul hr' hx' hx (by positivity)) (sq_nonneg _)
    _ = (32*C/ρ^2*(j+1)^8)/m/U := by field_simp; ring
    _ ≤ exp (j/8)/m/U := div_le_div_of_nonneg_right
      (div_le_div_of_nonneg_right hscale hm.le) hu.le
    _ = _ := by
      rw [exp_sub,exp_sub,exp_log hu,show exp U = m by rw [hU,exp_log hm]]

theorem short_factor {A ρ C : ℝ} (ha : 0 < A) (hr : 0 < ρ) (hc : 0 < C) (D : ℝ) :
    ∀ᶠ j : ℝ in atTop, ∀ m U X rate : ℝ, 0 < m → U = log m → 10 ≤ U → 2*U ≤ m →
      2*j ≤ U → 0 ≤ X → X ≤ C*(j+1)^4/U → rate+m ≤ m*(U+log U+D) →
      let r := ⌊m*(1+j/U)⌋₊
      A * (r.factorial:ℝ) * X^r ≤ (ρ*m/(4*(j+1)^2))^(2*r) * exp (-(rate+m)) := by
  filter_upwards [short_factor_scale hr hc,eventually_ge_atTop (1:ℝ),
    eventually_ge_atTop (8*log A),eventually_ge_atTop (8*D)] with j hscale hj hA hD
  intro m U X rate hm hU hu hm' hj' hx hx' hrate r
  have hj₀ := zero_lt_one.trans_le hj
  have hu₀ : 0 < U := by linarith only [hu]
  have hm₁ : 1 ≤ m := by linarith only [hu,hm']
  obtain ⟨hrm,hru,hgain⟩ := short_factor_order hm hu hm' hj hj'
  have hratio := short_factor_ratio hm hU hu₀ hj₀ hr hc hx hx' hscale hru
  have hf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  let t := ρ*m/(4*(j+1)^2)
  have ht : 0 < t := by unfold t; positivity
  rw [mul_comm _ (exp _),← div_le_iff₀ (pow_pos ht (2*r))]
  calc
    _ ≤ A*(r:ℝ)^r*X^r/t^(2*r) := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf ha.le)
        (pow_nonneg hx _)) (by positivity)
    _ = A*((r:ℝ)*X/t^2)^r := by
      rw [pow_mul, mul_assoc, ← mul_pow, mul_div_assoc, ← div_pow]
    _ ≤ A*exp (j/8-U-log U)^r :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio r) ha.le
    _ = exp (log A + r*(j/8-U-log U)) := by rw [exp_add,exp_log ha,exp_natCast_mul]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hlog := log_nonneg (show 1 ≤ U by linarith only [hu])
      linarith only [hA,le_mul_of_one_le_left hj₀.le hm₁,hrate,hgain,
        mul_le_mul_of_nonneg_left hD hm.le,mul_le_mul_of_nonneg_right hru hj₀.le,
        mul_le_mul_of_nonneg_right hrm hlog]

end ShellAnalysis.V08
