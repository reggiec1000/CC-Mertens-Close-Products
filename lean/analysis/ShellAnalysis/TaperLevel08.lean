import ShellAnalysis.TaperScale08
import ShellAnalysis.TaperBudget08

/-! # Paper 1, §§7–8. A uniform prime polynomial with the sharp gamma cost

The coefficients here are fixed by the normalized gamma taper. The
remaining prime sum has no prime powers and no free coefficient choices.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

def gammaPrime (H m Y : ℝ) : ℕ → ℂ :=
  taperPrime (gammaTaper (log m)) (1/Y) (H/m)

theorem taper_level (htap : TaperMajorant) {l u ρ : ℝ} (hl : 0 < l) (hr : 0 < ρ) :
    ∀ᶠ H : ℝ in atTop, ∀ T m Y : ℝ, 0 < T → log T = H → H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      ∀ t ∈ Icc T (2*T), zetaLog (1/2+1/Y) t ≤
        m*(log m + log (Y/H) + gammaCost + ρ/2) +
          (primePoly (H/m) (gammaPrime H m Y) t).re := by
  obtain ⟨C,t₀,hform⟩ := htap
  have he : 0 < ρ/4 := by positivity
  obtain ⟨d,hd,hcost⟩ := gamma_cost_eventually he
  obtain ⟨V,hV⟩ := eventually_atTop.mp hcost
  have hu : Tendsto (fun H : ℝ => log (H^(1/3:ℝ))) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3))
  filter_upwards [taper_scale (u := u) hl hd,taper_power_budget C he,hu.eventually_ge_atTop V,
    tendsto_exp_atTop.eventually_ge_atTop (max (2*π) t₀)] with H hs hp hv ht₀
  intro T m Y ht hlog hm hξ hy t ht'
  obtain ⟨hh,hj,hU,hm₁,ha,haπ,hup,ha',hy₀,hsmall,hhalf,hlα,hlogd,hD,hid⟩ := hs m Y hm hξ hy
  have hm₀ := zero_lt_one.trans_le hm₁
  have hα : 0 < 1/Y := by positivity
  have hV' := hV (log m) (hv.trans (log_le_log (rpow_pos_of_pos hh _) hm))
  rw [← hlog,exp_log ht] at ht₀
  obtain ⟨htπ,ht₁⟩ := max_le_iff.mp ht₀
  have hheight : H ≤ log t := hlog.symm.trans_le (log_le_log ht ht'.1)
  have hz := hform t (1/Y) (H/m) (ht₁.trans ht'.1) hα hhalf haπ
    (hup.trans (rpow_le_rpow hh.le hheight (by norm_num))) hlα _ (gamma_taper hU)
  have hpow := hp m (1/Y) (H/m) t hh hj hm hU hα ha ha' hD
  have hdet := taper_height_cost ht hlog ht' htπ hh hm₀ hy₀ he hhalf hid
    (fun α a hα' ha₀ h₁ h₂ => hV' α a hα' ha₀ (h₁.trans hsmall) (h₂.trans hlogd))
  rw [Complex.add_re] at hz
  unfold gammaPrime
  linarith only [hz,hpow,hdet]

end ShellAnalysis.V08
