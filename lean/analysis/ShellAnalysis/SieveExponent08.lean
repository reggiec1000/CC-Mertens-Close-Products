import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-! # Paper 1, §4.3. Scalar estimates for a block of conductors

Using the uniform bound J/a ≤ 2/5, both bases in the large sieve
argument are bounded by exp(−11a/20). The floor in v costs at most
exp(a), including the block v = 0.
-/
namespace ShellAnalysis.V08
open Real

theorem sieve_exponent {a H J F : ℝ} (ha : 0 < a) (hj : 1000 ≤ J) (he : exp J = H)
    (hk : J/a ≤ 2/5) (hf : 1 ≤ F) (hf' : log F ≤ H/8) :
    let v := ⌊2*log F/a⌋₊
    let R := exp (a*(1-4/J))
    (v:ℝ)*J ≤ H ∧ (exp a)^v ≤ F^2 ∧ F^2 * (100*H/R)^v ≤ exp a * F^(9/10:ℝ) ∧
      F^2 * (H/R)^(2*v) ≤ exp a * F^(9/10:ℝ) := by
  intro v R
  have hH : 0 < H := (exp_pos J).trans_eq he
  have hJ : 0 < J := by linarith only [hj]
  have hR : 0 < R := exp_pos _
  have hF : 0 < F := zero_lt_one.trans_le hf
  have hlog := log_nonneg hf
  have hja := (div_le_iff₀ ha).mp hk
  have hv : (v:ℝ)*a ≤ 2*log F := (le_div_iff₀ ha).mp (Nat.floor_le (by positivity))
  have hv' : 2*log F < ((v:ℝ)+1)*a := (div_lt_iff₀ ha).mp (Nat.lt_floor_add_one _)
  have hsq : F^2 = exp (2*log F) := by
    simpa only [Nat.cast_ofNat, exp_log hF] using (exp_natCast_mul 2 (log F)).symm
  have h₁ : (v:ℝ)*J ≤ H := by
    have h : J ≤ a := by linarith only [ha,hja]
    exact (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg v)).trans
      (by linarith only [hv,hf',hH])
  have h₂ : (exp a)^v ≤ F^2 := by rw [hsq, ← exp_natCast_mul, exp_le_exp]; exact hv
  have hbase : 100*H/R ≤ exp (-(11/20)*a) := by
    have hfrac : 4/J ≤ 1/250 := (div_le_iff₀ hJ).mpr (by linarith only [hj])
    have h100 : (100:ℝ) ≤ exp 100 := by linarith only [add_one_le_exp 100]
    calc
      _ ≤ exp 100 * H / R := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h100 hH.le) hR.le
      _ = exp (100+J - a*(1-4/J)) := by rw [exp_sub, exp_add, he]
      _ ≤ _ := exp_le_exp.mpr (by
        linarith only [hj,hja, mul_le_mul_of_nonneg_left hfrac ha.le])
  have h₃ : F^2 * (100*H/R)^v ≤ exp a * F^(9/10:ℝ) := by
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hbase v)
      (sq_nonneg F)).trans ?_
    rw [hsq, ← exp_natCast_mul, rpow_def_of_pos hF, ← exp_add, ← exp_add, exp_le_exp]
    linarith only [hv',ha]
  refine ⟨h₁,h₂,h₃,?_⟩
  have hb : H/R ≤ 100*H/R := div_le_div_of_nonneg_right (by linarith only [hH]) hR.le
  have hb' : H/R ≤ 1 := (hb.trans hbase).trans
    (exp_le_one_iff.mpr (by linarith only [ha]))
  have hs : (H/R)^2 ≤ H/R := by
    rw [sq]
    exact mul_le_of_le_one_right (by positivity) hb'
  rw [pow_mul]
  exact le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (sq_nonneg _)
    (hs.trans hb) v) (sq_nonneg F)) h₃

end ShellAnalysis.V08
