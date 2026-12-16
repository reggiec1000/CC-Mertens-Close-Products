import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform log cost of an inverse moment bin (§5)

For a level m, let Y = √L Z^(1+τ), R = max(log(Y/H),0) and V = log J.
The two rate estimates allow a common error C m and the upper threshold
allows a step of D Z. The theorem `bin_step_le` bounds the logarithm of
the resulting bin cost by a fixed multiple of √L / Z^(1+τ).
-/

noncomputable section
namespace ShellAnalysis

/-- A uniform substitute for maximizing H log⁺(D/H). The case H > Y
is included. The constant 1 in place of 1/e is sufficient here. -/
theorem log_bin_le {Y H m a E : ℝ} (hY : 0 < Y) (hH : 0 < H)
    (hm : 0 ≤ m) (ha : 0 ≤ a) (hsize : m ≤ a*H) (hE : 0 ≤ E) :
    m * (max (Real.log (Y/H)) 0 - E) ≤ a*Y * Real.exp (-E) := by
  rcases le_total (Real.log (Y/H)) 0 with h | h
  · rw [max_eq_right h]
    exact (mul_nonpos_of_nonneg_of_nonpos hm (sub_nonpos.mpr hE)).trans (by positivity)
  rw [max_eq_left h]
  calc
    _ ≤ m * Real.exp (Real.log (Y/H) - E) :=
      mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (Real.log (Y/H) - E)]) hm
    _ ≤ a*H * Real.exp (Real.log (Y/H) - E) :=
      mul_le_mul_of_nonneg_right hsize (Real.exp_pos _).le
    _ = _ := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_log (div_pos hY hH)]
      field_simp

/-- The cutoff supplies J^a in the denominator, the tail supplies J^b. -/
theorem level_cost_le {Y H J m a b C : ℝ} (hY : 0 < Y) (hH : 0 < H)
    (hJ : 0 < J) (hm : 0 ≤ m) (hsize : m ≤ 2*H/J^a) (hE : C ≤ b*Real.log J) :
    m * (max (Real.log (Y/H)) 0 - (b*Real.log J - C)) ≤
      2 * Real.exp C * (Y/J^(a+b)) := by
  have hsize' : m ≤ (2/J^a)*H := by rwa [div_mul_eq_mul_div]
  have ht := log_bin_le hY hH hm (by positivity) hsize' (sub_nonneg.mpr hE)
  refine ht.trans (le_of_eq ?_)
  rw [neg_sub, Real.exp_sub, mul_comm b, ← Real.rpow_def_of_pos hJ, Real.rpow_add hJ]
  ring

/-- If the total denominator exponent is at least 2+2τ, the loss from
replacing J by Z/3 is at most 3^(2+2τ). -/
theorem bin_scale_le {L Z J τ p : ℝ} (hZ : 3 ≤ Z) (hJ : Z/3 ≤ J)
    (hτ : 0 ≤ τ) (hp : 2+2*τ ≤ p) :
    (Real.sqrt L * Z^(1+τ))/J^p ≤
      (3 : ℝ)^(2+2*τ) * (Real.sqrt L / Z^(1+τ)) := by
  have hz : 0 < Z := by linarith
  have hj : 1 ≤ J := by linarith
  have hpow : (Z/3)^(2+2*τ) ≤ J^p :=
    (Real.rpow_le_rpow (by positivity) hJ (by positivity)).trans
      (Real.rpow_le_rpow_of_exponent_le hj hp)
  have hsum : Z^(2+2*τ) = Z^(1+τ) * Z^(1+τ) := by
    rw [← Real.rpow_add hz]
    congr 1
    ring
  calc
    _ ≤ (Real.sqrt L * Z^(1+τ))/(Z/3)^(2+2*τ) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hpow
    _ = _ := by
      rw [Real.div_rpow hz.le (by norm_num), hsum, div_div_eq_mul_div]
      have hpos := Real.rpow_pos_of_pos hz (1+τ)
      field_simp

/-- A single explicit bound for both levels of Proposition 4.1.
Here u = log m. The cost applies with equality at the lower-level
power endpoint τ = 1/4. The tail hypothesis itself is a separate input. -/
theorem bin_step_le {L Z J H m τ C D u threshold rate : ℝ}
    (hL : 0 < L) (hZ : 3 ≤ Z) (hJ : Z/3 ≤ J) (hH : 0 < H)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/4)
    (hlarge : C + 3 ≤ Real.log J) (hD : 0 ≤ D) (hscale : Z ≤ Real.sqrt L/Z^(1+τ))
    (hm : 0 ≤ m) (hmax : m ≤ 2*H/J)
    (hnext : threshold ≤
      m * (u + max (Real.log ((Real.sqrt L * Z^(1+τ))/H)) 0 + 3) + D*Z)
    (hlow : m < H/J^(3/2 : ℝ) → m * (u + Real.log J - C) ≤ rate)
    (hhigh : H/J^(3/2 : ℝ) ≤ m → m * (u + (1+2*τ)*Real.log J - C) ≤ rate) :
    threshold - rate ≤
      (2 * Real.exp (C+3) * (3 : ℝ)^(2+2*τ) + D) * (Real.sqrt L/Z^(1+τ)) := by
  have hz : 0 < Z := by linarith
  have hj : 1 ≤ J := by linarith
  have hj' : 0 < J := by linarith
  have bound (a b : ℝ) (hs : m ≤ 2*H/J^a) (hb : 1 ≤ b)
      (hp : 2+2*τ ≤ a+b) (hr : m * (u + b*Real.log J - C) ≤ rate) :
      threshold - rate ≤
        (2 * Real.exp (C+3) * (3 : ℝ)^(2+2*τ) + D) * (Real.sqrt L/Z^(1+τ)) := by
    have hE : C+3 ≤ b*Real.log J :=
      hlarge.trans (le_mul_of_one_le_left (Real.log_nonneg hj) hb)
    have h₁ := level_cost_le (Y := Real.sqrt L * Z^(1+τ)) (by positivity) hH hj' hm hs hE
    have h₂ := mul_le_mul_of_nonneg_left (bin_scale_le (L := L) hZ hJ hτ hp)
      (show 0 ≤ 2*Real.exp (C+3) by positivity)
    calc
      _ ≤ m * (max (Real.log ((Real.sqrt L * Z^(1+τ))/H)) 0 -
          (b*Real.log J - (C+3))) + D*Z := by linarith
      _ ≤ _ := by
        rw [add_mul, mul_assoc (2 * Real.exp (C+3))]
        exact add_le_add (h₁.trans h₂) (mul_le_mul_of_nonneg_left hscale hD)
  rcases lt_or_ge m (H/J^(3/2 : ℝ)) with h | h
  · apply bound (3/2) 1 _ le_rfl (by linarith) (by simpa only [one_mul] using hlow h)
    have : 0 ≤ H/J^(3/2 : ℝ) := by positivity
    linarith [show 2*H/J^(3/2 : ℝ) = 2*(H/J^(3/2 : ℝ)) by ring]
  · apply bound 1 (1+2*τ) _ (by linarith) (by linarith) (hhigh h)
    simpa only [Real.rpow_one] using hmax

/-- The actual logarithmic thresholds of §4, starting at m₀. -/
def levels (L Z H m₀ τ : ℝ) (j : ℕ) : ℝ :=
  let m := m₀ + j
  m * (Real.log m + max (Real.log ((Real.sqrt L * Z^(1+τ))/H)) 0 + 3)

/-- Control the change of m log m by log(m+1) + 1. -/
theorem threshold_step {m R Z : ℝ} (hm : 1 ≤ m) (hz : 3 ≤ Z)
    (hu : Real.log (m+1) ≤ 3*Z) (hr : 0 ≤ R) (hr' : R ≤ 2*Z) :
    m * (Real.log m + R + 3) ≤ (m+1) * (Real.log (m+1) + R + 3) ∧
    (m+1) * (Real.log (m+1) + R + 3) ≤ m * (Real.log m + R + 3) + 7*Z := by
  have hm' : 0 < m := by linarith
  constructor
  · have hl := Real.log_le_log hm' (show m ≤ m+1 by linarith)
    exact mul_le_mul (by linarith) (by linarith) (by linarith [Real.log_nonneg hm])
      (by linarith)
  · have h := Real.log_le_sub_one_of_pos (show 0 < (m+1)/m by positivity)
    rw [Real.log_div (by positivity) hm'.ne'] at h
    have hd : m * ((m+1)/m - 1) = 1 := by field_simp; ring
    linarith [mul_le_mul_of_nonneg_left h hm'.le]

theorem log_shift_le {L Z H τ : ℝ} (hL : 0 < L) (hZ : 3 ≤ Z)
    (hz : Z = Real.log L) (hH : 1 ≤ H) (hτ : τ ≤ 1/2) :
    max (Real.log ((Real.sqrt L * Z^(1+τ))/H)) 0 ≤ 2*Z := by
  have hz' : 0 < Z := by linarith
  have hh : 0 < H := by linarith
  rw [Real.log_div (by positivity) hh.ne', Real.log_mul (by positivity) (by positivity),
    Real.log_sqrt hL.le, Real.log_rpow hz']
  have h₁ := mul_le_mul_of_nonneg_right hτ (Real.log_nonneg (show 1 ≤ Z by linarith))
  have h₂ := Real.log_le_sub_one_of_pos hz'
  have h₃ := Real.log_nonneg hH
  exact max_le (by linarith) (by linarith)

theorem start_size {L H m : ℝ} (hL : 0 < L) (hH : 1 ≤ H)
    (hh : H ≤ 3*L) (hm : m ≤ 2*H^(1/3 : ℝ)) : m ≤ 6*L^(1/3 : ℝ) := by
  have hp : (3 : ℝ)^(1/3 : ℝ) ≤ 3 := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (3 : ℝ) by norm_num) (show (1/3 : ℝ) ≤ 1 by norm_num)
  have h := Real.rpow_le_rpow (by linarith) hh (show 0 ≤ (1/3 : ℝ) by norm_num)
  rw [Real.mul_rpow (by norm_num) hL.le] at h
  linarith [mul_le_mul_of_nonneg_right hp (Real.rpow_pos_of_pos hL (1/3)).le]

/-- The exponent multiplier before paying for the number of bins. -/
def levelConstant (τ C : ℝ) : ℝ := 2 * Real.exp (C+3) * (3 : ℝ)^(2+2*τ) + 36

/-- The total exponent multiplier, including log (n+1). -/
def binConstant (τ C : ℝ) : ℝ := levelConstant τ C + 3

/-- All scalar inputs to the first-moment estimate for the actual levels.
The two scale inequalities are available eventually from the estimates
on the low-height power and on log log x in ShellAnalysis.Scale. -/
theorem all_bin_costs (L Z J H m₀ τ C : ℝ) (n : ℕ) (rate : ℕ → ℝ)
    (hL : 0 < L) (hz : Z = Real.log L) (hZ : 3 ≤ Z)
    (hJ : Z/3 ≤ J) (hH : 1 ≤ H) (hh : H ≤ 3*L)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/4) (hlarge : C + 3 ≤ Real.log J)
    (hscale : Z ≤ Real.sqrt L/Z^(1+τ))
    (hsmall : L^(1/3 : ℝ) * Z ≤ Real.sqrt L/Z^(1+τ))
    (hm₀ : 1 ≤ m₀) (hstart : m₀ ≤ 2*H^(1/3 : ℝ)) (hend : m₀ + n ≤ 2*H/J)
    (hlow : ∀ j < n, m₀+j < H/J^(3/2 : ℝ) →
      (m₀+j) * (Real.log (m₀+j) + Real.log J - C) ≤ rate j)
    (hhigh : ∀ j < n, H/J^(3/2 : ℝ) ≤ m₀+j →
      (m₀+j) * (Real.log (m₀+j) + (1+2*τ)*Real.log J - C) ≤ rate j) :
    let B := levels L Z H m₀ τ
    let A := levelConstant τ C * (Real.sqrt L / Z^(1+τ))
    (∀ j < n, B j ≤ B (j+1)) ∧ B 0 ≤ A ∧
    (∀ j < n, B (j+1) - rate j ≤ A) ∧
    A + Real.log ((n : ℝ)+1) ≤ binConstant τ C * (Real.sqrt L / Z^(1+τ)) := by
  let R := max (Real.log ((Real.sqrt L * Z^(1+τ))/H)) 0
  have hr : R ≤ 2*Z := log_shift_le hL hZ hz hH (by linarith : τ ≤ 1/2)
  have hnat (i : ℕ) : 0 ≤ (i : ℝ) := by positivity
  have hz' : 0 < Z := by linarith
  have hj : 1 ≤ J := by linarith
  have hlim : m₀+n ≤ 6*L := by
    have := div_le_self (show 0 ≤ 2*H by linarith) hj
    linarith
  have hu (m : ℝ) (hm : 0 < m) (h : m ≤ m₀+n) : Real.log m ≤ 3*Z := by
    have hl := Real.log_le_log hm (h.trans hlim)
    rw [Real.log_mul (by norm_num) hL.ne'] at hl
    linarith [Real.log_le_sub_one_of_pos (show 0 < (6 : ℝ) by norm_num)]
  have hidx (j : ℕ) (hj : j < n) : m₀+j+1 ≤ m₀+n := by
    have : (j : ℝ)+1 ≤ n := by exact_mod_cast hj
    linarith
  have hs (j : ℕ) (hj : j < n) :=
    threshold_step (m := m₀+j) (by linarith [hnat j]) hZ
      (hu _ (by linarith [hnat j]) (hidx j hj))
      (show 0 ≤ R from le_max_right _ _) hr
  have ht : 0 ≤ Real.sqrt L / Z^(1+τ) := by linarith
  have hc : 36 ≤ levelConstant τ C :=
    le_add_of_nonneg_left (by positivity)
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j hj
    simp only [levels, Nat.cast_succ, ← add_assoc]
    exact (hs j hj).1
  · have hb := hu m₀ (by linarith) (by linarith [hnat n])
    simp only [levels, Nat.cast_zero, add_zero]
    calc
      _ ≤ m₀ * (6*Z) := mul_le_mul_of_nonneg_left
        (show Real.log m₀ + R + 3 ≤ 6*Z by linarith) (by linarith)
      _ ≤ (6*L^(1/3 : ℝ)) * (6*Z) :=
        mul_le_mul_of_nonneg_right (start_size hL hH hh hstart) (by linarith)
      _ = 36 * (L^(1/3 : ℝ) * Z) := by ring
      _ ≤ _ := mul_le_mul hc hsmall (by positivity) (by linarith)
  · intro j hj
    have hmax : m₀+j ≤ 2*H/J := by linarith [hidx j hj]
    have hcost := bin_step_le hL hZ hJ (by linarith) hτ hτ' hlarge
      (show 0 ≤ (7 : ℝ) by norm_num) hscale
      (show 0 ≤ m₀+j by linarith [hnat j])
      hmax (hs j hj).2 (hlow j hj) (hhigh j hj)
    simp only [levels, Nat.cast_succ, ← add_assoc]
    exact hcost.trans (mul_le_mul_of_nonneg_right (by unfold levelConstant; linarith) ht)
  · have hlog := hu ((n : ℝ)+1) (by positivity) (by linarith)
    rw [binConstant, add_mul (levelConstant τ C)]
    linarith

end ShellAnalysis
