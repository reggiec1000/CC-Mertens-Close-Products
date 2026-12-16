import ShellAnalysis.ShortFactor08
import ShellAnalysis.ShortJoin08
import ShellAnalysis.ShortMass08
import ShellAnalysis.ShortRate08

/-! # Paper 1, §§6–8. The short polynomial for the gamma taper

Choose the mass constant first, then a single cutoff large enough to
pay for the requested decay. Both are independent of the height and
level. This proves the last prime input for the sharp transfer. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set PrimeWindow

theorem gamma_short_budget : GammaShortBudget := by
  intro l u η ρ A hl _ he _ hr _ ha
  obtain ⟨C,hc,hmass⟩ := short_mass (u := u) hl
  obtain ⟨J,hJ⟩ := eventually_atTop.mp (short_factor ha hr hc (rateConstant u η))
  let K := max 1 J
  have hk : 1 ≤ K := le_max_left _ _
  refine ⟨K,zero_lt_one.trans_le hk,?_⟩
  filter_upwards [eventually_comap.mp ((short_scale hl hk).and hmass)] with H hready
  intro T m Y ht hlog hm hξ hY
  let i : PrimeWindow l u := ⟨H,m,Y,hm,hξ,hY⟩
  obtain ⟨hs,hcost⟩ := hready i rfl
  let β := gammaPrime i.H i.m i.Y
  change ShortRemainder A T i.m ρ (edgeRate gammaVariance η 0 i.H i.m)
    (strip i.a 0 (i.cutoff K) β)
  rw [← ShortScale.first i K]
  refine short_join ht β (i.steps K) (i.boundary K) (i.order K) (i.threshold K ρ)
    hs.decreasing (ShortScale.last i K) (fun k _ => hs.positive hr k) (hs.thresholds hr _)
    hs.count (fun k h => (hs.length h).trans_eq hlog.symm) ?_
  intro k h
  obtain ⟨h₁,h₂⟩ := hs.index h
  have hX := hcost (K+k) (i.boundary K (k+1)) h₁ h₂ (hs.next_boundary h)
  have hj : J ≤ K+k :=
    (le_max_right 1 J).trans (le_add_of_nonneg_right (Nat.cast_nonneg k))
  have hb : i.boundary K k = i.cutoff (K+k) := ite_eq_left h
  rw [hb]
  exact hJ (K+k) hj i.m i.U _ _ hs.pos rfl hs.ten hs.size h₂
    (Finset.sum_nonneg fun _ _ => sq_nonneg _) hX (hs.rate he)

end ShellAnalysis.V08
