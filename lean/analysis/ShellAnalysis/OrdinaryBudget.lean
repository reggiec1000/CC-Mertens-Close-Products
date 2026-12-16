import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Data.Nat.Factorial.Basic

/-!
# Scalar budget for ordinary moments at the top of the prime range

The ith strip is assigned the threshold m exp(−i) / 4. The factor
exp(4i) in its Markov bound is paid for by the increase in moment order.
All inequalities here are uniform in the real level m.
-/

noncomputable section
namespace ShellAnalysis.Ordinary
open Real Filter Asymptotics

structure Params (H m J V a : ℝ) : Prop where
  hJ : 40 ≤ J
  hV : 1 ≤ V
  thin : 200 * V ≤ J
  hm : J ≤ m
  lo : J / 3 ≤ log m
  hi : log m ≤ J
  width : J / 2 ≤ a
  length : a * m = H
  logJ : log J = V

theorem eventual_params :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H ^ (1/3 : ℝ) ≤ m → m ≤ 2 * H / log H →
      Params H m (log H) (log (log H)) (H / m) := by
  have ht := tendsto_log_atTop.comp tendsto_log_atTop
  have h₁ := (isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1/3 by norm_num)).bound
    (show (0:ℝ) < 1 by norm_num)
  have h₂ := tendsto_log_atTop.eventually
    ((isLittleO_log_rpow_rpow_atTop 1 (show (0:ℝ) < 1 by norm_num)).bound
      (show (0:ℝ) < 1/200 by norm_num))
  filter_upwards [eventually_gt_atTop (0 : ℝ), tendsto_log_atTop.eventually_ge_atTop 40,
    ht.eventually_ge_atTop 1, h₁, h₂] with H hH hJ hV h₁ h₂
  intro m hl hu
  change 1 ≤ log (log H) at hV
  have hj : 0 < log H := by linarith
  have hv : 0 < log (log H) := by linarith
  have hm := (Real.rpow_pos_of_pos hH _).trans_le hl
  refine ⟨hJ, hV, ?_, ?_, ?_, ?_, ?_, div_mul_cancel₀ H hm.ne', rfl⟩
  · have h : log (log H) ≤ 1/200 * log H := by
      simpa only [Real.rpow_one, Real.norm_of_nonneg hj.le, Real.norm_of_nonneg hv.le] using h₂
    linarith
  · refine le_trans ?_ hl
    simpa only [Real.rpow_one, Real.norm_of_nonneg hj.le,
      Real.norm_of_nonneg (Real.rpow_nonneg hH.le _), one_mul] using h₁
  · have h := log_le_log (Real.rpow_pos_of_pos hH _) hl
    rw [Real.log_rpow hH] at h
    linarith
  · exact log_le_log hm (hu.trans ((div_le_iff₀ hj).mpr
      (by nlinarith only [mul_le_mul_of_nonneg_left (show 2 ≤ log H by linarith) hH.le])))
  · rw [le_div_iff₀ hm]
    linarith only [(le_div_iff₀ hj).mp hu]

def edge (a J V : ℝ) (i : ℕ) : ℝ :=
  max (a * (1 - 100 * V / J)) (a * (1 - 100 * i / J))

def ord (m J : ℝ) (i : ℕ) : ℕ := ⌊m * (1 + 100 * i / J)⌋₊

def threshold (m : ℝ) (i : ℕ) : ℝ := m / 4 * exp (-(i : ℝ))

theorem threshold_sum (m : ℝ) (hm : 0 < m) (n : ℕ) :
    ∑ i ∈ Finset.range n, threshold m i ≤ m / 2 := by
  induction n with
  | zero => simp only [Finset.range_zero, Finset.sum_empty]; positivity
  | succ n ih =>
    have step (i : ℕ) : threshold m (i+1) = threshold m i * exp (-1) := by
      rw [threshold, threshold, Nat.cast_succ, neg_add, exp_add, mul_assoc]
    have h : exp (-1) ≤ 1/2 := by
      rw [exp_neg, ← one_div]
      apply one_div_le_one_div_of_le (by norm_num)
      linarith [Real.add_one_le_exp 1]
    rw [Finset.sum_range_succ']
    simp_rw [step]
    rw [← Finset.sum_mul]
    have h' := (mul_le_mul_of_nonneg_right ih (exp_pos _).le).trans
      (mul_le_mul_of_nonneg_left h (by positivity))
    simp only [threshold, Nat.cast_zero, neg_zero, exp_zero, mul_one] at h' ⊢
    linarith

variable {H m J V a A C : ℝ}
namespace Params

variable (q : Params H m J V a)
include q

theorem posJ : 0 < J := by linarith [q.hJ]
theorem posV : 0 < V := by linarith [q.hV]
theorem posm : 0 < m := q.posJ.trans_le q.hm
theorem posa : 0 < a := (half_pos q.posJ).trans_le q.width

theorem anti : Antitone (edge a J V) := by
  intro i j hij
  have hj := q.posJ
  have ha := q.posa
  unfold edge
  gcongr

theorem initial : edge a J V 0 = a := by
  simp only [edge, Nat.cast_zero, mul_zero, zero_div, sub_zero, mul_one]
  apply max_eq_right
  have hv := q.posV
  have hj := q.posJ
  exact mul_le_of_le_one_right q.posa.le (by rw [sub_le_self_iff]; positivity)

theorem terminal : edge a J V ⌈V⌉₊ = a * (1 - 100 * V / J) := by
  have hj := q.posJ
  have ha := q.posa
  apply max_eq_left
  gcongr
  exact Nat.le_ceil V

theorem edge_formula {i : ℕ} (hi : i < ⌈V⌉₊) :
    edge a J V i = a * (1 - 100 * i / J) := by
  have hj := q.posJ
  have ha := q.posa
  apply max_eq_right
  gcongr
  exact (Nat.lt_ceil.mp hi).le

theorem edge_lower (i : ℕ) : a / 2 ≤ edge a J V i := by
  have h : 100 * V / J ≤ 1/2 := (div_le_iff₀ q.posJ).mpr (by linarith [q.thin])
  exact le_trans (by nlinarith only [mul_le_mul_of_nonneg_left h q.posa.le])
    (le_max_left (a * (1 - 100 * V / J)) _)

theorem edge_width {i : ℕ} (hi : i < ⌈V⌉₊) :
    edge a J V i - edge a J V (i+1) ≤ 100 * a / J := by
  rw [q.edge_formula hi]
  apply le_trans (sub_le_sub_left (le_max_right _ (a * (1 - 100 * ((i + 1 : ℕ) : ℝ) / J))) _)
  rw [Nat.cast_succ]
  exact le_of_eq (by ring)

theorem order_length {i : ℕ} (hi : i < ⌈V⌉₊) :
    (ord m J i : ℝ) * edge a J V i ≤ H := by
  have hj := q.posJ
  have hm := q.posm
  have he := (half_pos q.posa).le.trans (q.edge_lower i)
  refine (mul_le_mul_of_nonneg_right (Nat.floor_le
    (show 0 ≤ m * (1 + 100 * (i:ℝ) / J) by positivity)) he).trans ?_
  rw [q.edge_formula hi, ← q.length]
  nlinarith only [mul_nonneg (mul_pos q.posa hm).le (sq_nonneg (100 * (i:ℝ) / J))]

theorem order_upper {i : ℕ} (hi : i < ⌈V⌉₊) :
    (ord m J i : ℝ) ≤ 2 * m := by
  have hj := q.posJ
  have hm := q.posm
  have h : 100 * (i:ℝ) / J ≤ 1 := (div_le_iff₀ hj).mpr
    (by linarith [Nat.lt_ceil.mp hi, q.thin])
  exact (Nat.floor_le (show 0 ≤ m * (1 + 100 * (i:ℝ) / J) by positivity)).trans
    (by nlinarith only [mul_le_mul_of_nonneg_left h hm.le])

private theorem gain {i : ℕ} (hi : i < ⌈V⌉₊) :
    m * (log m + V) + (ord m J i : ℝ) * (4*i) - 2*m ≤
      (ord m J i : ℝ) * (log m + V) := by
  have hj := q.posJ
  have hm := q.posm
  have hlow : 0 < log m + V := by linarith [q.lo, q.posV]
  have h₁ : m * (100 * (i:ℝ) / J) * (J / 3) ≤
      m * (100 * (i:ℝ) / J) * (log m + V) :=
    mul_le_mul_of_nonneg_left (by linarith [q.lo, q.posV]) (by positivity)
  rw [show m * (100 * (i:ℝ) / J) * (J / 3) = 100 * m * i / 3 by field_simp] at h₁
  have h₂ : m * (1 + 100 * i / J) ≤ (ord m J i : ℝ) + 1 := (Nat.lt_floor_add_one _).le
  linarith only [h₁, mul_le_mul_of_nonneg_right h₂ hlow.le, q.hi, q.thin, q.hm, hj,
    mul_le_mul_of_nonneg_right (q.order_upper hi) (Nat.cast_nonneg (α := ℝ) i),
    mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) i)]

private theorem ratio {i : ℕ} (hi : i < ⌈V⌉₊) (hc : 0 < C) :
    (ord m J i : ℝ) * (C * exp (2 * i) / J) / (threshold m i)^2 ≤
      exp (log (32*C) + 4 * i - (log m + V)) := by
  have hj := q.posJ
  have hm := q.posm
  calc
    _ ≤ (2 * m) * (C * exp (2 * i) / J) / (threshold m i)^2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (q.order_upper hi)
        (by positivity)) (sq_nonneg _)
    _ = _ := by
      rw [threshold, exp_sub, exp_add, exp_log (by positivity : 0 < 32*C),
        exp_add, exp_log hm, ← q.logJ, exp_log hj, exp_neg,
        show 4 * (i:ℝ) = 2 * i + 2 * i by ring, exp_add,
        show 2 * (i:ℝ) = (i:ℝ) + i by ring, exp_add]
      field_simp
      ring

theorem markov {i : ℕ} (hi : i < ⌈V⌉₊) (hA : 0 < A) (hc : 0 < C) {X : ℝ}
    (hx : 0 ≤ X) (hx' : X ≤ C * exp (2*i) / J) :
    let r := ord m J i
    A * (r.factorial:ℝ) * X^r / (threshold m i)^(2*r) ≤
      exp (-m * (log m + V - (2 + 2 * |log (32*C)| + |log A|))) := by
  intro r
  have hm := q.posm
  have h1 : 1 ≤ m := by linarith [q.hJ, q.hm]
  have hf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  calc
    _ ≤ A * (r:ℝ)^r * (C * exp (2 * i) / J)^r / (threshold m i)^(2*r) := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul (mul_le_mul_of_nonneg_left hf hA.le) (pow_le_pow_left₀ hx hx' r)
          (pow_nonneg hx _) (by positivity)) (by unfold threshold; positivity)
    _ = A * ((r:ℝ) * (C * exp (2 * i) / J) / (threshold m i)^2)^r := by
      rw [pow_mul, mul_assoc, ← mul_pow, mul_div_assoc, ← div_pow]
    _ ≤ A * exp (log (32*C) + 4 * i - (log m + V))^r := by
      have hj := q.posJ
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (q.ratio hi hc) r) hA.le
    _ = exp (log A + r * (log (32*C) + 4 * i - (log m + V))) := by
      rw [exp_add, exp_log hA, exp_natCast_mul]
    _ ≤ _ := by
      apply exp_le_exp.mpr
      have hlog : (r:ℝ) * log (32*C) ≤ 2 * m * |log (32*C)| :=
        (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg r)).trans
          (mul_le_mul_of_nonneg_right (q.order_upper hi) (abs_nonneg _))
      have hA' : log A ≤ m * |log A| :=
        (le_abs_self _).trans (le_mul_of_one_le_left (abs_nonneg _) h1)
      linarith only [hlog, hA', q.gain hi]

theorem sum_budget (D : ℝ) :
    (∑ _i ∈ Finset.range ⌈V⌉₊, exp (-m * (log m + V - D))) ≤
      exp (-m * (log m + V - (D + 1))) := by
  have h : (⌈V⌉₊ : ℝ) ≤ exp m :=
    (Nat.ceil_lt_add_one q.posV.le).le.trans ((by linarith [q.thin, q.hm, q.posV] :
      V + 1 ≤ m + 1).trans (add_one_le_exp _))
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  congr 1
  ring

end Params
end ShellAnalysis.Ordinary
