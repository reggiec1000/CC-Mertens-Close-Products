import ShellAnalysis.TaperOrigin08
import ShellAnalysis.TaperExPoint08
import ShellAnalysis.MajorantSize

/-! # Paper 1, §§7 and 8.3. Uniform deterministic cost

Fix the cost tolerance before choosing the small-shift window. The
same window controls the logarithmic error, the taper multiplier, and
the loss from normalization, uniformly for large U.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Topology

/-- Keep the loss proportional to v as v tends to zero. -/
theorem taper_log_loss {v : ℝ} (hv : 0 < v) :
    log (1/(1-exp (-v))) ≤ log (1/v) + v := by
  have hd : 0 < 1-exp (-v) := sub_pos.mpr (exp_lt_one_iff.mpr (neg_neg_of_pos hv))
  have h₁ : 1/(1-exp (-v)) ≤ 1 + 1/v := by
    have he := add_one_le_exp v
    rw [div_le_iff₀ hd, exp_neg]
    have hp := exp_pos v
    field_simp
    linarith
  refine (log_le_log (by positivity) h₁).trans ?_
  rw [show 1+1/v = (1/v)*(1+v) by rw [mul_add,mul_one,div_mul_cancel₀ _ hv.ne',add_comm],
    log_mul (by positivity) (by positivity)]
  exact add_le_add le_rfl (by linarith only [log_le_sub_one_of_pos (show 0 < 1+v by positivity)])

private theorem gamma_cost_window {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ d < 1 ∧ d+(1+d)*gammaCost/(1-d)^2 < gammaCost+ε := by
  let F (d : ℝ) := d+(1+d)*gammaCost/(1-d)^2
  have hF : ContinuousAt F 0 := by
    unfold F
    fun_prop (disch := norm_num)
  have hzero : F 0 < gammaCost+ε := by simpa [F] using he
  have hnear : ∀ᶠ d : ℝ in 𝓝 0, F d < gammaCost+ε := hF.eventually (gt_mem_nhds hzero)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hnear
  let d := min (r/2) (1/2)
  have hd : 0 < d := by unfold d; positivity
  refine ⟨d,hd,lt_of_le_of_lt (min_le_right _ _) (by norm_num),h ?_⟩
  rw [Real.dist_eq,sub_zero,abs_of_pos hd]
  exact (min_le_left _ _).trans_lt (half_lt_self hr)

theorem gamma_cost_eventually {ε : ℝ} (he : 0 < ε) :
    ∃ d : ℝ, 0 < d ∧ ∀ᶠ U : ℝ in atTop, ∀ α a : ℝ, 0 < α → 0 < a → α*a ≤ d →
      log (1/(α*a)) ≤ (1+d)*U →
      log (1/(1-exp (-(α*a)))) + taperLambda α a * (taperAuto (gammaTaper U) 0-1) ≤
        log (1/(α*a)) + gammaCost + ε := by
  obtain ⟨d,hd,hd₁,hbudget⟩ := gamma_cost_window he
  refine ⟨d,hd,?_⟩
  filter_upwards [eventually_ge_atTop (10:ℝ),eventually_ge_atTop (5/d)] with U hu hu'
  intro α a hα ha hsmall hl
  have hu₀ : 0 < U := by linarith only [hu]
  have hn : 1-d ≤ gammaNorm U := by
    refine le_trans (sub_le_sub_left ?_ _) (gamma_norm hu).1
    rw [div_le_iff₀ hu₀,mul_comm]
    exact (div_le_iff₀ hd).mp hu'
  have hd₀ := sub_pos.mpr hd₁
  have hc : 0 < gammaCost := by rw [gamma_cost]; norm_num
  have hmult : taperLambda α a ≤ (1+d)*U := max_le (by positivity) (by linarith only [hl])
  obtain ⟨hpos,hmax⟩ := gamma_origin hu
  have hcorr : taperLambda α a * (taperAuto (gammaTaper U) 0-1) ≤
      (1+d)*gammaCost/(1-d)^2 := by
    calc
      _ ≤ (1+d)*U * (gammaCost/(U*(gammaNorm U)^2)) :=
        mul_le_mul hmult hmax (sub_nonneg.mpr hpos) (by positivity)
      _ = (1+d)*gammaCost/(gammaNorm U)^2 := by
        rw [← mul_div_assoc,show (1+d)*U*gammaCost = U*((1+d)*gammaCost) by ring,
          mul_div_mul_left _ _ hu₀.ne']
      _ ≤ _ := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_left₀ hd₀.le hn 2)
  linarith only [hbudget,hcorr,hsmall,taper_log_loss (mul_pos hα ha)]

end ShellAnalysis.V08
