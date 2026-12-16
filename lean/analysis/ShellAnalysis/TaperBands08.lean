import ShellAnalysis.TaperInputs08
import ShellAnalysis.TaperLinear08
import ShellAnalysis.TaperGrid08

/-! # Paper 1, §§6–8. Building the bands from two prime estimates

The cutoff is chosen from the short-strip budgets first. The grid and
the explicit bound 50(1+K) are independent of the variance tolerance. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

theorem gamma_band_fit (hv : GammaPrimeVariance) {n : ℕ} (G : EdgeGrid n)
    {l u δ : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hd : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ m Y : ℝ, H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      BandFit G (gridVariance G) (50*(1+G.K)) δ H m (gammaPrime H m Y) := by
  filter_upwards [gamma_variance_grid hv G hl hlu hd,
    taper_scale (u := u) hl zero_lt_one] with H hvar hscale
  intro m Y hm hξ hY
  refine ⟨?_,fun i => hvar i m Y hm hξ hY⟩
  intro i p hp
  obtain ⟨_,_,hu,_,ha,_,_,_,hy,_,_,_,hd',_,_⟩ := hscale m Y hm hξ hY
  obtain ⟨hcut,_,hedge⟩ := Finset.mem_filter.mp hp
  have hU : 0 ≤ log m := by linarith only [hu]
  have hD : max (log (1/((1/Y)*(H/m)))) 0 ≤ 2*log m :=
    max_le (by linarith only [hd']) (by positivity)
  refine (taper_coeff_linear (gamma_taper hu) (by positivity : 0 < 1/Y)
    (zero_lt_one.trans_le ha) hU hD hcut).trans ?_
  linarith only [hedge.trans_le (G.stop i)]

theorem band_construction_of_gamma (htap : TaperMajorant)
    (hv : GammaPrimeVariance) (hs : GammaShortBudget) : BandConstruction := by
  intro b η _ _ he he' l u ρ A hl hlu hr hr' ha
  obtain ⟨K,hk,haway⟩ := hs l u η ρ A hl hlu he he' hr hr' ha
  obtain ⟨n,G,rfl,hw⟩ := taper_grid hk hr
  refine ⟨n,G,50*(1+G.K),by positivity,hw,?_⟩
  intro δ hd
  obtain ⟨H₀,hready⟩ := eventually_atTop.mp
    ((gamma_band_fit hv G hl hlu hd).and (haway.and (gamma_dominates (u := u) htap G hl hr)))
  have hx : Tendsto (fun x : ℝ => (log x)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop
  filter_upwards [hx.eventually_ge_atTop H₀] with x h₀
  intro Y T ht hlo _ H m hm _ hξ hY
  have hm' : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  obtain ⟨hfit,hshort,hdom⟩ := hready H (h₀.trans hlo)
  exact ⟨gammaPrime H m Y,_,hfit m Y hm' hξ hY,
    hshort T m Y ht rfl hm' hξ hY,hdom T m Y ht rfl hm' hξ hY⟩

end ShellAnalysis.V08
