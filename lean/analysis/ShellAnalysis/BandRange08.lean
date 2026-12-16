import ShellAnalysis.Mass08
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Moment orders and absorption on the short excess range

For E ≤ H/a the number of neighbouring integers contributes at most a
constant to the power r. The bound is uniform over the full band range.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

theorem range_order :
    ∀ᶠ T : ℝ in atTop, let H := log T; let J := log H
      ∀ a E : ℝ, 0 < a → 1/J ≤ J/a → J/a ≤ 3/5 → 0 ≤ E → E ≤ H/a →
        20 ≤ J ∧ J ≤ a ∧ 1 ≤ ⌊(H+E)/a⌋₊ ∧ E ≤ (⌊(H+E)/a⌋₊ : ℝ) + 1 := by
  have ht : Tendsto (fun T : ℝ => log (log T)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, ht.eventually_ge_atTop 20,
    tendsto_log_atTop.eventually (isLittleO_pow_log_id_atTop (n := 2)).eventuallyLE]
    with T hH hJ hsq
  intro H J a E ha hl hu he he'
  have hj : 0 < J := by linarith only [show 20 ≤ J from hJ]
  change ‖J^2‖ ≤ ‖H‖ at hsq
  rw [Real.norm_of_nonneg (sq_nonneg J), Real.norm_of_nonneg hH.le] at hsq
  have hja : J ≤ a := by linarith only [ha,(div_le_iff₀ ha).mp hu]
  have hah : a ≤ H := by linarith only [hsq,(div_le_div_iff₀ hj ha).mp hl]
  have horder : 1 ≤ (H+E)/a := (one_le_div ha).mpr (by linarith only [hah,he])
  refine ⟨hJ,hja,Nat.le_floor (by simpa only [Nat.cast_one] using horder),?_⟩
  exact (he'.trans (div_le_div_of_nonneg_right (le_add_of_nonneg_right he) ha.le)).trans
    (Nat.lt_floor_add_one _).le

theorem absorb_neighbours {A E J w : ℝ} {r : ℕ} (ha : 0 < A) (hj : 0 < J)
    (hr : 1 ≤ r) (hw : 0 ≤ w) (hu : w ≤ 100/J) (he : E ≤ (r:ℝ)+1) :
    A * ((r.factorial:ℝ) * (w^r + w^r * (2*exp E))) ≤
      (r.factorial:ℝ) * ((max A 1 * 3 * exp 2 * 100) / J)^r := by
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have he' : exp E ≤ (exp 2)^r := by
    rw [← exp_natCast_mul, exp_le_exp]
    linarith only [hr',he]
  have hone : 1 ≤ (exp 2)^r :=
    one_le_pow₀ (one_le_exp_iff.mpr (by norm_num))
  have hcost : A * (1 + 2*exp E) ≤ (max A 1 * 3 * exp 2)^r := by
    have hA : A ≤ (max A 1)^r :=
      (le_max_left _ _).trans (le_self_pow₀ (le_max_right _ _) (Nat.ne_of_gt hr))
    have h3 : (3:ℝ) ≤ 3^r := le_self_pow₀ (by norm_num) (Nat.ne_of_gt hr)
    rw [mul_pow, mul_pow, mul_assoc]
    refine mul_le_mul hA ?_ (by positivity) (by positivity)
    linarith only [he',hone,mul_le_mul_of_nonneg_right h3 (pow_nonneg (exp_pos 2).le r)]
  calc
    _ = (r.factorial:ℝ) * (A * (1 + 2*exp E) * w^r) := by ring
    _ ≤ (r.factorial:ℝ) * ((max A 1 * 3 * exp 2)^r * (100/J)^r) :=
      mul_le_mul_of_nonneg_left
        (mul_le_mul hcost (pow_le_pow_left₀ hw hu r) (by positivity) (by positivity))
        (Nat.cast_nonneg _)
    _ = _ := by
      rw [← mul_pow]
      congr 2
      rw [eq_div_iff hj.ne', mul_assoc, div_mul_cancel₀ _ hj.ne']

end ShellAnalysis.V08
