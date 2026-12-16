import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Paper 1, §6.1. Small-conductor exponents on the edge prime interval

With coefficients 1/p, a short moment of order v = ⌊(1+5r) log F/a⌋
suffices. Indeed (1−2r)(1+5r) ≥ 1+r when 0 < r ≤ 1/10. This saves
enough to cancel the conductor weight, including the case v = 0.
-/
namespace ShellAnalysis.V08
open Real

theorem shift_exponent {a H J F : ℝ} (hj : 1000 ≤ J) (he : exp J = H)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 1/10) (hja : 2*J ≤ r*a)
    (hf : 1 ≤ F) (hf' : log F ≤ H/2) :
    let v := ⌊(1+5*r)*log F/a⌋₊
    let R := exp (a*(1-r))
    (v:ℝ)*1 ≤ H ∧ (exp a)^v ≤ F^2 ∧ F^2 * (100*H/R)^v ≤ exp a * F^(1-r) ∧
      F^2 * (H/R)^(2*v) ≤ exp a * F^(1-r) := by
  intro v R
  have hH : 0 < H := (exp_pos J).trans_eq he
  have ha₁ : 1 ≤ a := le_of_mul_le_mul_left (by linarith only [hj,hja,hr']) hr
  have ha := zero_lt_one.trans_le ha₁
  have hR : 0 < R := exp_pos _
  have hF : 0 < F := zero_lt_one.trans_le hf
  have hlog := log_nonneg hf
  have hv : (v:ℝ)*a ≤ 2*log F := by
    refine ((le_div_iff₀ ha).mp (Nat.floor_le (by positivity : 0 ≤ (1+5*r)*log F/a))).trans ?_
    exact mul_le_mul_of_nonneg_right (by linarith only [hr']) hlog
  have hv' : (1+5*r)*log F < ((v:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hsq : F^2 = exp (2*log F) := by
    simpa only [Nat.cast_ofNat, exp_log hF] using (exp_natCast_mul 2 (log F)).symm
  have h₁ : (v:ℝ)*1 ≤ H := by
    exact (mul_le_mul_of_nonneg_left ha₁ (Nat.cast_nonneg v)).trans
      (by linarith only [hv,hf',hH])
  have h₂ : (exp a)^v ≤ F^2 := by rw [hsq, ← exp_natCast_mul, exp_le_exp]; exact hv
  have hbase : 100*H/R ≤ exp (-(1-2*r)*a) := by
    have h100 : (100:ℝ) ≤ exp 100 := by linarith only [add_one_le_exp 100]
    calc
      _ ≤ exp 100 * H / R := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h100 hH.le) hR.le
      _ = exp (100+J - a*(1-r)) := by rw [exp_sub, exp_add, he]
      _ ≤ _ := exp_le_exp.mpr (by
        linarith only [hj,hja])
  have h₃ : F^2 * (100*H/R)^v ≤ exp a * F^(1-r) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase v)
      (sq_nonneg F)).trans ?_
    rw [hsq, ← exp_natCast_mul, rpow_def_of_pos hF, ← exp_add, ← exp_add, exp_le_exp]
    have hmargin : 1+r ≤ (1-2*r)*(1+5*r) := by
      linarith only [hr,mul_le_mul_of_nonneg_right hr' hr.le]
    have hround := mul_le_mul_of_nonneg_left hv'.le (by linarith only [hr'] : 0 ≤ 1-2*r)
    linarith only [hround,mul_le_mul_of_nonneg_right hmargin hlog,mul_pos hr ha]
  refine ⟨h₁,h₂,h₃,?_⟩
  have hb : H/R ≤ 100*H/R := div_le_div_of_nonneg_right (by linarith only [hH]) hR.le
  have hb' : H/R ≤ 1 := (hb.trans hbase).trans
    (exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith only [hr']) ha.le))
  have hs : (H/R)^2 ≤ H/R := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hb'
  rw [pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (hs.trans hb) v) (sq_nonneg F)) h₃

theorem shift_balance {u v : ℕ} {C F X a S Y r : ℝ}
    (hC : 0 < C) (hF : 0 < F) (hX : 0 < X) (hv : 2*v ≤ u)
    (hS : S ≤ 2*C*(exp a * F^(1-r))) (hY : F^2 * Y ≤ exp a * F^(1-r)) :
    X * F^(r-1) * 100^(u-2*v) * (2^(2*v-1) * (S + 2*F^2 * Y)) ≤
      X * exp a * ((200:ℝ)^u * (2*C+2)) := by
  have hsum : S + 2*F^2*Y ≤ (2*C+2) * (exp a * F^(1-r)) := by
    linarith only [hS,hY]
  have hcost : (100:ℝ)^(u-2*v) * 2^(2*v-1) ≤ 200^u := by
    rw [show (200:ℝ) = 100 * 2 by norm_num, mul_pow]
    exact mul_le_mul (pow_le_pow_right₀ (by norm_num) (Nat.sub_le _ _))
      (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
  have hF' : F^(r-1) * F^(1-r) = 1 := by
    rw [← rpow_add hF, show r - 1 + (1 - r) = 0 by ring, rpow_zero]
  let A := X * F^(r-1)
  have hA : 0 ≤ A := by unfold A; positivity
  rw [← mul_assoc, mul_assoc (X * _)]
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hcost hA) (by positivity)).trans_eq ?_
  unfold A
  calc
    _ = X * exp a * ((200:ℝ)^u * (2*C+2)) * (F^(r-1) * F^(1-r)) := by ring
    _ = _ := by rw [hF',mul_one]

end ShellAnalysis.V08
