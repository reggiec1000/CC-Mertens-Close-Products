import ShellAnalysis.TaperLevel08
import ShellAnalysis.TaperPartition08
import ShellAnalysis.TaperEdge08

/-! # Paper 1, §§6–8. Two remaining estimates for the explicit prime sum

The first is an asymptotic for a weighted prime sum on a single fixed
interval. The second asks for the length and scalar moment budgets of
the shorter strips. Neither includes a hypothesis on zeta values, a
probability estimate or an adjustable choice of the coefficients. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Set

def gammaPrimeMass (r s H m Y : ℝ) : ℝ :=
  log m * ∑ p ∈ (primeCutoff (H/m)).filter
    (fun p : ℕ => log m * (1 - log p/(H/m)) ∈ Ico r s),
      ‖gammaPrime H m Y p‖^2/(p:ℝ)

def GammaPrimeVariance : Prop :=
  ∀ l u r s δ : ℝ, 0 < l → l ≤ u → 0 ≤ r → r < s → 0 < δ →
    ∀ᶠ H : ℝ in atTop, ∀ m Y : ℝ, H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      |gammaPrimeMass r s H m Y - gammaBand r s| ≤ δ

def GammaShortBudget : Prop :=
  ∀ l u η ρ A : ℝ, 0 < l → l ≤ u → 0 < η → η < 66/107 →
    0 < ρ → ρ ≤ 1/2 → 0 < A →
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ H : ℝ in atTop, ∀ T m Y : ℝ, 0 < T → log T = H →
      H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      ShortRemainder A T m ρ (edgeRate gammaVariance η 0 H m)
        (strip (H/m) 0 ((H/m)*(1-K/log m)) (gammaPrime H m Y))

theorem gamma_variance_grid (hv : GammaPrimeVariance) {n : ℕ} (G : EdgeGrid n)
    {l u δ : ℝ} (hl : 0 < l) (hlu : l ≤ u) (hd : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ i : Fin n, ∀ m Y : ℝ, H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      |gammaPrimeMass (G.left i) (G.right i) H m Y - gridVariance G i| ≤ δ :=
  eventually_all.mpr fun i => hv l u _ _ δ hl hlu (G.start i) (G.width i) hd

theorem gamma_dominates (htap : TaperMajorant) {n : ℕ} (G : EdgeGrid n)
    {l u ρ : ℝ} (hl : 0 < l) (hr : 0 < ρ) :
    ∀ᶠ H : ℝ in atTop, ∀ T m Y : ℝ, 0 < T → log T = H → H^(1/3:ℝ) ≤ m →
      m*(log H)^2/H ∈ Icc l u → Y/(H*log H) ∈ Icc l u →
      Dominates T Y m ρ (edgePoly G H m (gammaPrime H m Y))
        (strip (H/m) 0 ((H/m)*(1-G.K/log m)) (gammaPrime H m Y)) := by
  filter_upwards [taper_level (u := u) htap hl hr,eventually_gt_atTop (1:ℝ)] with H hz hh
  intro T m Y ht hlog hm hξ hY t ht'
  have hm₁ := (one_lt_rpow hh (by norm_num : (0:ℝ) < 1/3)).trans_le hm
  have h := hz T m Y ht hlog hm hξ hY t ht'
  rw [edge_split G,edge_remainder_strip G (zero_lt_one.trans hh) hm₁,Complex.add_re] at h
  rw [hlog,add_assoc]
  exact h.trans (add_le_add le_rfl (add_le_add (Complex.re_le_norm _) (Complex.re_le_norm _)))

end ShellAnalysis.V08
