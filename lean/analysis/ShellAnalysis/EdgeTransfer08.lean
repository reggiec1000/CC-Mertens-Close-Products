import ShellAnalysis.EdgeMajorant08
import ShellAnalysis.EdgeUnion08
import ShellAnalysis.SharpProfile08

/-! # Paper 1, §§6.3 and 8. From mixed moments and a majorant to Theorem 1

The tolerance for the variance is chosen only after the order window.
The deterministic estimates and the mixed moments are still hypotheses.
All large-value probabilities are derived here. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter MeasureTheory Set ShellAnalysis.Paper2

theorem profile_tail_of_bands (hmix : MixedMoments) (hbands : BandConstruction) :
    ProfileTail := by
  intro b η hb hb' he he' l u ε hl hlu hε
  let ρ := min (ε/9) (1/2)
  have hp : 0 < ρ := by unfold ρ; positivity
  have hp' : ρ ≤ 1/2 := min_le_right _ _
  have htol : 9*ρ ≤ ε := by linarith only [show ρ ≤ ε/9 from min_le_left _ _]
  have hv : 0 < gammaVariance := by rw [gamma_variance]; norm_num
  obtain ⟨A,ha,hmajor⟩ := exists_majorant
  obtain ⟨n,G,B,hB,hwidth,hbuild⟩ := hbands b η hb hb' he he' l u ρ A hl hlu hp hp' ha
  obtain ⟨C,hC,hprof⟩ := sharp_tail_union n hl (hl.trans_le hlu) G.pos.le he hv hp hp'
  obtain ⟨δ,hd,hjoint⟩ := hmix n G (gridVariance G) (gridVariance_pos G) B l u η C ρ
    hB hl hlu he he' hC hp
  obtain ⟨H₀,hready⟩ := eventually_atTop.mp (hprof.and hjoint)
  have hx : Tendsto (fun x : ℝ => (log x)^(1/3:ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp tendsto_log_atTop
  filter_upwards [hbuild δ hd, hx.eventually_ge_atTop H₀,
    hx.eventually_gt_atTop 1] with x hblock h₀ h₁
  intro Y T ht hlo hhi H m hm hm' hξ hd'
  obtain ⟨β,F,hfit,hshort,hdom⟩ := hblock T ht hlo hhi m hm hm' hξ hd'
  obtain ⟨hunion,hmoment⟩ := hready H (h₀.trans hlo)
  have hH : 1 < H := h₁.trans_le hlo
  have hH₀ := zero_lt_one.trans hH
  have hJ := log_pos hH
  have hlow : H^(1/3:ℝ) ≤ (m:ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr hm)
  have hhigh : (m:ℝ) ≤ 2*H/log H :=
    (Nat.cast_le.mpr hm'.le).trans (Nat.floor_le (by positivity))
  obtain ⟨μ,hμ,hmaj⟩ := hmajor T ht
  have hrem := short_remainder_mass ha ht hmaj hshort
  have hj := hmoment T ht rfl m hm hm' hξ β hfit
  refine le_trans (hunion T m ht rfl hlow hhigh hξ G.left (gridVariance G)
    (edgePoly G H m β) F {t | (m:ℝ)*(log m+log (Y/H)+2+gammaCost) < zetaLog (1/2+1/Y) t}
    (fun i => ⟨G.start i,(G.width i).le.trans (G.stop i)⟩)
    (gridVariance_pos G) (gridVariance_sum G hwidth) (continuous_edgePoly G H m β)
    hj hrem (fun t ht' h => hdom.cover t ht' h)) ?_
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr (neg_le_neg ?_)) ht.le
  unfold edgeRate
  exact mul_le_mul_of_nonneg_left (sub_le_sub le_rfl htol) (Nat.cast_nonneg _)

/-- Paper 1, Theorem 1 with the explicit coefficient. -/
theorem sharp_mertens_of_bands (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hmix : MixedMoments) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh h21 hB hs (profile_tail_of_bands hmix hbands)

theorem sharp_mertens_of_bands_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hmix : MixedMoments) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_bands rh (lemma21_of_zero_formulas rh hc hw) hB hs hmix hbands

/-- Corollary B.3 from the same six inputs. -/
theorem sharp_dyadic_of_bands (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hmix : MixedMoments) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh h21 hB hs (profile_tail_of_bands hmix hbands)

end ShellAnalysis.V08
