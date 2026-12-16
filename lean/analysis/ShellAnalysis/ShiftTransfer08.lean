import ShellAnalysis.ShiftResidue08
import ShellAnalysis.JointTransfer08

/-! # Paper 1. From conductor estimates to mixed moments and the sharp bound

Below excess 1/2, only the multiplicative large sieve is needed for
the mixed moments. The sharp coefficient uses the entire open range
up to 66/107 and therefore still needs the discrepancy estimate.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

theorem mixed_moments_below_half (hs : MultiplicativeLargeSieve)
    {n : ℕ} (G : EdgeGrid n) {D : Fin n → ℝ} (hd : ∀ i, 0 < D i)
    {B l u η C ρ : ℝ} (hB : 0 < B) (hl : 0 < l) (hu : l ≤ u)
    (he : 0 < η) (he' : η < 1/2) (hc : 0 < C) (hp : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ T : ℝ, 0 < T → log T = H →
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Set.Icc l u →
        ∀ β : ℕ → ℂ, BandFit G D B δ H m β →
          JointMoment T m η C ρ G.left D (edgePoly G H m β) := by
  obtain ⟨θ,hθ,ht⟩ := exists_between he'
  obtain ⟨σ,hσ,hg⟩ := exists_between hθ
  apply mixed_at G hd hB hl hu hc hp
  intro M hM
  refine (joint_nearby_at G.pos hl hu he (by linarith only [he']) hc hM
    ⟨θ,σ,hσ,hg,by linarith only [ht],?_⟩).mono (fun _ h => Or.inr h)
  filter_upwards [shift_below_half (K := G.K) (u := u) (C := C+2*u) hs hl
    (he.trans hθ).le ht hg] with H h
  intro m hm _ hξ k hk t _
  exact h m ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hξ k hk t

theorem mixed_moments_of_discrepancy (hs : MultiplicativeLargeSieve)
    (hd : ShiftDiscrepancy) : MixedMoments :=
  mixed_moments_of_residue (residue_of_discrepancy hs hd)

theorem profile_tail_of_discrepancy (hs : MultiplicativeLargeSieve)
    (hd : ShiftDiscrepancy) (hbands : BandConstruction) : ProfileTail :=
  profile_tail_of_residue (residue_of_discrepancy hs hd) hbands

/-- Paper 1, Theorem 1 with the explicit coefficient. -/
theorem sharp_mertens_of_discrepancy (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hd : ShiftDiscrepancy) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_profile rh h21 hB hs (profile_tail_of_discrepancy hs hd hbands)

theorem sharp_mertens_of_discrepancy_zeros (rh : RiemannHypothesis)
    (hc : CompletedComparison) (hw : WeilEstimate) (hB : Bourgain)
    (hs : MultiplicativeLargeSieve) (hd : ShiftDiscrepancy) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp ((cStar+ε) * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  sharp_mertens_of_discrepancy rh (lemma21_of_zero_formulas rh hc hw) hB hs hd hbands

/-- Corollary B.3 from the same six inputs. -/
theorem sharp_dyadic_of_discrepancy (rh : RiemannHypothesis) (h21 : Lemma21)
    (hB : Bourgain) (hs : MultiplicativeLargeSieve)
    (hd : ShiftDiscrepancy) (hbands : BandConstruction) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp ((2*cStar+ε) * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  sharp_dyadic_of_profile rh h21 hB hs (profile_tail_of_discrepancy hs hd hbands)

end ShellAnalysis.V08
