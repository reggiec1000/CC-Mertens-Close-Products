import ShellAnalysis.SharpAbsorb08
import ShellAnalysis.SharpContour08
import ShellAnalysis.SharpEndpoint08
import ShellAnalysis.SharpMoment08
import ShellAnalysis.SharpVertical08

/-! # Paper 1, §8.2. Keeping the coefficient through Perron's formula

Use the fixed initial abscissa 21/20 of the existing truncation proof.
For any fixed 0 < b ≤ 1 the two leading terms contribute 1/b and ωb.
No input here is an estimate for the summatory Möbius function.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set MeasureTheory

theorem sharp_half (rh : RiemannHypothesis) (h21 : Lemma21)
    {b ω δ ε : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hw : 0 < ω)
    (hd : 0 < δ) (he : 0 < ε) (hm : FirstMomentAt b ω) :
    ∀ᶠ x : ℝ in atTop, (∃ n : ℕ, x = (n:ℝ)+1/2) →
      |mertens x| ≤ √x * exp ((1/b + (ω+δ)*b + ε) * scale (1/2) x) := by
  obtain ⟨C,hcont⟩ := sharp_contour rh h21 hb hb'
  obtain ⟨D,hlow⟩ := sharp_low rh hb hb'
  have ha : 0 < (ω+δ)*b := by positivity
  have hk : 0 < 1/b + (ω+δ)*b := by positivity
  have hlittle := below_scale ((isLittleO_low_scale (1/2)).const_mul_left D) ha
  filter_upwards [hcont,hlow,hlittle,sharp_blocks rh hb hb' hd hm,low_interval_range,
    sharp_height_range hb hb',sharp_absorb C hk.le he, eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_gt_atTop 1]
    with x hper hlo hien hblock ht hy hab hx hl
  intro hhalf
  obtain ⟨hs,hs'⟩ := sharp_shift_bounds hy.1
  have hline := sharp_line rh hx hs hs'.ne ht.1 ht.2
    (fun t h => (hlo t h).trans (exp_le_exp.mpr hien)) hblock
  rw [sharp_shift_power hb hx hl, mul_assoc (√x), ← exp_add, ← add_mul] at hline
  exact (hper hhalf).trans ((add_le_add le_rfl hline).trans hab)

/-- For each fixed b in (0,1] and any positive first-moment rate ω,
the leading coefficient is at most 1/b + ωb. -/
theorem sharp_perron (rh : RiemannHypothesis) (h21 : Lemma21)
    {b ω : ℝ} (hb : 0 < b) (hb' : b ≤ 1) (hw : 0 < ω)
    (hm : FirstMomentAt b ω) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((1/b + ω*b + ε) * scale (1/2) x) := by
  let δ := ε/(3*b)
  have hd : 0 < δ := by unfold δ; positivity
  have hε : 0 < ε/3 := by positivity
  have hhalf := sharp_half rh h21 hb hb' hw hd hε hm
  have h := sharp_endpoint (by positivity : 0 < 1/b + (ω+δ)*b + ε/3) hε hhalf
  have hcost : 1/b + (ω+δ)*b + ε/3 + ε/3 = 1/b + ω*b + ε := by
    unfold δ
    field_simp
    ring
  rwa [hcost] at h

end ShellAnalysis.V08
