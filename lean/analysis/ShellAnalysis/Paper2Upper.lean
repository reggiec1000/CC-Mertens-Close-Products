import ShellAnalysis.Paper2Lower
import ShellAnalysis.Paper2Euler
import ShellAnalysis.Paper2Rankin

/-!
# Paper 2, Lemma 2.4 on the compact range used by Paper 1

Move Rankin's exponent a fixed distance δ above α. The crude Euler bound
costs exp(100 log X / P^δ), eventually at most X^(ε/2), uniformly in P.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter V08

theorem smooth_upper : SmoothUpper := by
  intro ε he
  let δ := min (ε/2) (1/12)
  have hd : 0 < δ := by unfold δ; positivity
  have hdε : δ ≤ ε/2 := min_le_left _ _
  have hd' : δ ≤ 1/12 := min_le_right _ _
  have ht : Tendsto (fun x : ℝ => (log x)^δ) atTop atTop :=
    (tendsto_rpow_atTop hd).comp tendsto_log_atTop
  filter_upwards [eventually_ge_atTop (1 : ℝ), tendsto_log_atTop.eventually
    (eventually_gt_atTop 1), ht.eventually (eventually_ge_atTop (200/ε))] with X hx hX htX
  intro P hp hl hu U hu1 huX
  have hx0 := zero_lt_one.trans_le hx
  have hp0 := zero_lt_one.trans hp
  have hX0 := zero_lt_one.trans hX
  have hll := log_pos hX
  have hpl := log_pos hp
  have hple : log X ≤ P := (log_le_log_iff hX0 hp0).mp
    (by linarith only [hll, (le_div_iff₀ hll).mp hl])
  have hbig : 200/ε ≤ P^δ := le_trans htX (rpow_le_rpow hX0.le hple hd.le)
  let α := 1 - log (log X)/log P
  have ha : 1/3 ≤ α := by
    have h : log (log X)/log P ≤ 2/3 := (div_le_iff₀ hpl).mpr
      (by linarith only [(le_div_iff₀ hll).mp hl])
    unfold α
    linarith only [h]
  have ha' : α ≤ 2/3 := by
    have h : 1/3 ≤ log (log X)/log P := (le_div_iff₀ hpl).mpr
      (by linarith only [(div_le_iff₀ hll).mp hu])
    unfold α
    linarith only [h]
  have hP : P^(1-(α+δ)) = log X / P^δ := by
    rw [show 1-(α+δ) = log (log X)/log P - δ by unfold α; ring,
      rpow_sub hp0, rpow_def_of_pos hp0, mul_div_cancel₀ _ hpl.ne', exp_log hX0]
  have hcost : 100 * P^(1-(α+δ)) ≤ log X * (ε/2) := by
    rw [hP, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < P^δ)]
    linarith only [mul_le_mul_of_nonneg_left ((div_le_iff₀ he).mp hbig) hX0.le]
  have hu0 := zero_lt_one.trans_le hu1
  calc
    (psi U P : ℝ) ≤ _ := psi_rankin (s := α+δ) (by linarith only [ha,hd]) hp.le hu1
    _ ≤ U^(α+δ) * X^(ε/2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [rpow_def_of_pos hx0]
      exact (euler_bound (by linarith only [ha,hd]) (by linarith only [ha',hd']) hp.le).trans
        (exp_le_exp.mpr hcost)
    _ ≤ U^α * X^ε := by
      rw [rpow_add hu0, mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ X^δ * X^(ε/2) := mul_le_mul_of_nonneg_right
          (rpow_le_rpow hu0.le huX hd.le) (by positivity)
        _ ≤ X^ε := by
          rw [← rpow_add hx0]
          exact rpow_le_rpow_of_exponent_le hx (by linarith only [hdε])

theorem smooth_count : SmoothCount := smoothCount_of_upper smooth_upper

end ShellAnalysis.Paper2
