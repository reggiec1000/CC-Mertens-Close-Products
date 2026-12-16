import ShellAnalysis.OrdinaryBudget

/-! Scalar part of §5.4. Long moments allow a gain proportional to ξ.
The cap V suffices for the order bound. The cap 2V also localizes the sharp moment. -/

noncomputable section
namespace ShellAnalysis.V07
open Ordinary Real

def gain (c H J m : ℝ) := min (log J) (c * (m*J^2/H))

def rate (c D H m : ℝ) := m * (log m + (log (log H) + gain c H (log H) m) - D)

def cappedGain (c H J m : ℝ) := min (2*log J) (c * (m*J^2/H))

def cappedRate (c D H m : ℝ) := m * (log m + (log (log H) + cappedGain c H (log H) m) - D)

def order (H E z : ℝ) := ⌊(H+E)/z⌋₊

def cut (b z : ℝ) (j : ℕ) := z - (z-b) * (min (j : ℝ) 50 / 50)

theorem cut_anti {b z : ℝ} (h : b ≤ z) : Antitone (cut b z) := by
  intro i j hij
  have := sub_nonneg.mpr h
  unfold cut
  gcongr

theorem cut_start (b z : ℝ) : cut b z 0 = z := by simp [cut]

theorem cut_end (b z : ℝ) : cut b z 50 = b := by
  norm_num [cut]

theorem cut_width {b z : ℝ} {j : ℕ} (hj : j < 50) :
    cut b z j - cut b z (j+1) = (z-b)/50 := by
  have h : (j : ℝ) + 1 ≤ 50 := by exact_mod_cast hj
  rw [cut, cut, Nat.cast_succ, min_eq_left h, min_eq_left (by linarith : (j:ℝ) ≤ 50)]
  ring

variable {H m J V a δ z C : ℝ}

/-- The first substrip receives the shortest allowed moment. Rounding
costs at most one uniformly in both strip indices. -/
theorem long_orders (q : Params H m J V a) {i : ℕ} (hi : i < ⌈V⌉₊)
    (hz : a/2 ≤ z) (hz' : z ≤ edge a J V i) (hd : 0 < δ) (hd' : δ ≤ 1/2) :
    let ξ := m*J^2/H
    let r := order H (δ*m*J) z
    (r:ℝ) ≤ 4*m ∧ m * (1 + 100*(i:ℝ)/J + δ*ξ/J) ≤ (r:ℝ)+1 := by
  intro ξ r
  have ha := q.posa
  have hj := q.posJ
  have hm := q.posm
  have hh : 0 < H := q.length ▸ mul_pos ha hm
  have hzp := (half_pos ha).trans_le hz
  have hmul : δ*m*J ≤ H := by
    rw [← q.length]
    nlinarith only [mul_le_mul_of_nonneg_right q.width hm.le,
      mul_le_mul_of_nonneg_right hd' (mul_pos hm hj).le]
  constructor
  · refine (Nat.floor_le (show 0 ≤ (H+δ*m*J)/z by positivity)).trans ?_
    rw [div_le_iff₀ hzp]
    nlinarith only [hmul, mul_le_mul_of_nonneg_right hz hm.le, q.length]
  · refine le_trans ?_ (Nat.lt_floor_add_one _).le
    rw [le_div_iff₀ hzp]
    rw [q.edge_formula hi] at hz'
    have hx : 0 < ξ := by unfold ξ; positivity
    have hx' : m * (δ*ξ/J) * a = δ*m*J := by
      unfold ξ
      rw [← q.length]
      field_simp
    refine (mul_le_mul_of_nonneg_left hz' (by positivity)).trans ?_
    have hi' : 0 ≤ 100 * (i:ℝ) / J := by positivity
    nlinarith only [q.length, hx', mul_nonneg (mul_pos hm ha).le
      (sq_nonneg (100 * (i:ℝ) / J)), mul_nonneg (show 0 ≤ m*(δ*ξ/J)*a by positivity) hi']

theorem long_markov (q : Params H m J V a) (hc : 0 < C)
    (hd : 0 < δ) (hd' : δ ≤ 1/2) {i : ℕ} (hi : i < ⌈V⌉₊)
    (hz : a/2 ≤ z) (hz' : z ≤ edge a J V i) :
    let r := order H (δ*m*J) z
    (r.factorial : ℝ) * (C * exp (2*i)/J)^r / (threshold m i/50)^(2*r) ≤
      exp (-m * (log m + (V + cappedGain (δ/3) H J m) -
        (2 + 4 * |log (160000*C)|))) := by
  intro r
  have hm := q.posm
  have hj := q.posJ
  have hh : 0 < H := q.length ▸ mul_pos q.posa hm
  obtain ⟨hr, hr'⟩ := long_orders q hi hz hz' hd hd'
  change (r:ℝ) ≤ 4*m at hr
  let ξ := m*J^2/H
  change m*(1 + 100*(i:ℝ)/J + δ*ξ/J) ≤ (r:ℝ)+1 at hr'
  have hξ : 0 < ξ := by unfold ξ; positivity
  have hstep : m * (log m + (V + cappedGain (δ/3) H J m)) + (r:ℝ)*(4*i) - 2*m ≤
      (r:ℝ)*(log m + V) := by
    have hl := mul_le_mul_of_nonneg_left
      (show J/3 ≤ log m + V by linarith [q.lo, q.posV])
      (show 0 ≤ m*(100*i/J + δ*ξ/J) by positivity)
    rw [show m * (100*(i:ℝ)/J + δ*ξ/J) * (J/3) = m*(100*i+δ*ξ)/3 by
      field_simp] at hl
    have hg : cappedGain (δ/3) H J m ≤ δ/3 * ξ := min_le_right _ _
    linarith only [hl, mul_le_mul_of_nonneg_left hg hm.le,
      mul_le_mul_of_nonneg_right hr' (show 0 ≤ log m + V by linarith [q.lo,q.posV]),
      q.hi, q.thin, q.hm, hj, mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) i),
      mul_nonneg hm.le (Nat.cast_nonneg (α := ℝ) i)]
  have hf : (r.factorial:ℝ) ≤ (r:ℝ)^r := by exact_mod_cast Nat.factorial_le_pow r
  have hu : 0 < threshold m i / 50 := by unfold threshold; positivity
  have hratio : (r:ℝ) * (C * exp (2*i) / J) / (threshold m i/50)^2 ≤
      exp (log (160000*C) + 4 * i - (log m + V)) := by
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hr
      (show 0 ≤ C * exp (2*i) / J by positivity)) (sq_nonneg _)).trans_eq ?_
    rw [threshold, exp_sub, exp_add, exp_log (by positivity : 0 < 160000*C),
        exp_add, exp_log hm, ← q.logJ, exp_log hj, exp_neg,
        show 4 * (i:ℝ) = 2 * i + 2 * i by ring, exp_add,
        show 2 * (i:ℝ) = (i:ℝ) + i by ring, exp_add]
    field_simp
    ring
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hf
    (show 0 ≤ (C * exp (2*i)/J)^r by positivity)) (by positivity)).trans ?_
  rw [pow_mul, ← mul_pow, ← div_pow]
  refine (pow_le_pow_left₀ (by positivity) hratio r).trans ?_
  rw [← exp_natCast_mul, exp_le_exp]
  have hlog := (mul_le_mul_of_nonneg_left (le_abs_self (log (160000*C)))
    (Nat.cast_nonneg (α := ℝ) r)).trans (mul_le_mul_of_nonneg_right hr (abs_nonneg _))
  linarith only [hstep, hlog]

end ShellAnalysis.V07
