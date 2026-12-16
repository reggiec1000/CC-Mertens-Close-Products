import ShellAnalysis.ShiftSmall08
import ShellAnalysis.ShiftFull08
import ShellAnalysis.TheoremTwo08

/-! # Paper 1, §6.1. Residue estimates on both sides of 1/2

Below 1/2 the large sieve suffices for every shift. For larger
exponents the remaining hypothesis concerns only the sum of absolute
discrepancies after removing the small characters. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

/-- For each fixed σ < θ < 1/2 this holds uniformly for every integer t. -/
theorem shift_below_half (hs : MultiplicativeLargeSieve) {K l u C θ σ : ℝ}
    (hl : 0 < l) (ht : 0 ≤ θ) (ht' : θ < 1/2) (hg : σ < θ) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Set.Icc l u →
      ∀ k : ℕ, |(k:ℝ)-m| ≤ C*m/log H → ∀ t : ℤ,
        jointResidue (edgePool K H m)
          (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k t ≤
          (1/log H)^k * exp (-(σ*m*log H)) := by
  obtain ⟨A,hA,hls⟩ := hs
  filter_upwards [shift_small (K := K) (u := u) (C := C) hA hls hl
    (by linarith only [ht'] : θ ≤ 1) hg ht ht', eventually_gt_atTop (1:ℝ)] with H h hh
  intro m hm hξ k hk t
  have hj := log_pos hh
  refine (shift_all _ _ (L := θ*H)
    (fun _ hd => ⟨(shift_modulus hd).1,(shift_modulus hd).2.1⟩) t).trans ?_
  exact (h m hm hξ k hk).trans (div_le_self (by positivity) (by norm_num))

/-- This input remains to be derived from the dispersion estimate in §6.1.
Only η ≥ 1/2 is required. The cutoff is T^τ and the required saving is
any fixed power T^(-δ), uniformly in the shifts and orders. -/
def ShiftDiscrepancy : Prop :=
  ∀ K l u η C : ℝ, 0 < K → 0 < l → l ≤ u → 1/2 ≤ η → η < 66/107 → 0 < C →
    ∃ θ τ δ : ℝ, η < θ ∧ θ < 66/107 ∧ 0 < τ ∧ τ < 1/2 ∧ 0 < δ ∧ ∀ᶠ H : ℝ in atTop,
      ∀ m : ℕ, ⌈H^(1/3:ℝ)⌉₊ ≤ m → m < ⌊2*H/log H⌋₊ →
        (m:ℝ)*(log H)^2/H ∈ Set.Icc l u →
        ∀ k : ℕ, |(k:ℝ) - m| ≤ C*m/log H →
          ∀ t ∈ signedOffsets (exp (η*m*log H)),
            shiftError (edgePool K H m)
              (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k (τ*H) t ≤
              exp (-(δ*H))

theorem shift_power (hs : MultiplicativeLargeSieve) {K l u C θ σ τ δ : ℝ}
    (hl : 0 < l) (ht : θ ≤ 1) (hg : σ < θ) (hτ : 0 ≤ τ) (hτ' : τ < 1/2) (hd : 0 < δ) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Set.Icc l u →
      ∀ k : ℕ, |(k:ℝ)-m| ≤ C*m/log H → ∀ t : ℤ,
        shiftError (edgePool K H m)
          (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k (τ*H) t ≤ exp (-(δ*H)) →
        jointResidue (edgePool K H m)
          (jointDivisors (edgePool K H m) (exp (H/m)) (exp (θ*H))) k t ≤
          (1/log H)^k * exp (-(σ*m*log H)) := by
  obtain ⟨A,hA,hls⟩ := hs
  filter_upwards [shift_small (K := K) (u := u) (C := C) hA hls hl ht hg hτ hτ',
    shift_scale (K := K) (u := u) (C := C) hl (by norm_num : (0:ℝ) < 1/10) le_rfl,
    tendsto_log_atTop.eventually_ge_atTop (4*u/δ)] with H h hscale hδ
  intro m hm hξ k hk t herr
  obtain ⟨s,_,_,horder⟩ := hscale m hm hξ
  have hsmall := h m hm hξ k hk
  have hb := shift_error_budget s (hg.le.trans ht) (horder k hk).2 hξ.2
    (show 4*u ≤ δ*log H by rw [mul_comm δ]; exact (div_le_iff₀ hd).mp hδ)
  have hsum := add_le_add hsmall (herr.trans hb)
  rw [add_halves] at hsum
  refine (shift_split _ _ k (by norm_num : (0:ℝ) < 1)
    (fun _ hmem => (shift_modulus hmem).1) (τ*H) t).trans ?_
  simpa only [div_one,one_pow,one_mul] using hsum

theorem residue_of_discrepancy (hs : MultiplicativeLargeSieve)
    (hd : ShiftDiscrepancy) : ResidueEstimate := by
  intro K l u η C hK hl hu he he' hc
  rcases lt_or_ge η (1/2) with h|h
  · obtain ⟨θ,hθ,ht⟩ := exists_between h
    obtain ⟨σ,hσ,hg⟩ := exists_between hθ
    refine ⟨θ,σ,hσ,hg,by linarith only [ht],?_⟩
    filter_upwards [shift_below_half (K := K) (u := u) (C := C) hs hl
      (he.trans hθ).le ht hg] with H hh
    intro m hm _ hξ k hk t _
    exact hh m ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hξ k hk t
  · obtain ⟨θ,τ,δ,hθ,ht,hτ,hτ',hδ,herr⟩ := hd K l u η C hK hl hu h he' hc
    obtain ⟨σ,hσ,hg⟩ := exists_between hθ
    refine ⟨θ,σ,hσ,hg,ht,?_⟩
    filter_upwards [herr, shift_power (K := K) (u := u) (C := C) hs hl
      (by linarith only [ht] : θ ≤ 1) hg hτ.le hτ' hδ] with H h₁ h₂
    intro m hm hm' hξ k hk t ht'
    exact h₂ m ((Nat.le_ceil _).trans (Nat.cast_le.mpr hm)) hξ k hk t
      (h₁ m hm hm' hξ k hk t ht')

end ShellAnalysis.V08
