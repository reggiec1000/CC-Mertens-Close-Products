import ShellAnalysis.UniformBand

/-!
# Proposition 3.1 under the smoothed character estimate

This is the fixed-modulus argument of §3.4 in all three ranges, for
integer band endpoints P. The sole external input is the character
estimate of Lemma 2.4. The moment constant is uniform even in s, whereas
the threshold for H may depend on s.
-/

open MeasureTheory Set Real Filter Shell.Examples

namespace ShellAnalysis

theorem uniform_prime_moment (hc : SmoothedCharacterEstimate) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, 0 < s → s ≤ 2 →
      ∀ᶠ H : ℝ in atTop, ∀ P : ℕ, 1 < P →
        let T := exp H
        let a := log (P:ℝ)
        let J := log H
        let V := log J
        let k := J/a
        let r := ⌊(1+s*V/J)*H/a⌋₊
        1/(2*√J) ≤ k → k ≤ 0.51 →
        (k < 0.4 ∨
          (0.4 ≤ k ∧ k ≤ 1/2-5*V/J ∧ s < 1/2) ∨
          (1/2-5*V/J < k ∧ H/V^5 ≤ √(P:ℝ) ∧ s < 1/2)) →
        ∀ b : ℕ → ℂ, (∀ p ∈ primes P, ‖b p‖ ≤ 1) →
          (∫ t in Icc T (2*T),
            ‖∑ p ∈ (primes P).toFinset, b p / (p:ℂ) ^ ((1:ℂ)/2 + (t:ℂ)*Complex.I)‖^(2*r))
          / T ≤ (r.factorial:ℝ) * (C/a)^r := by
  obtain ⟨R, hr, hsup⟩ := uniform_band hc
  obtain ⟨C, hC, hmoment⟩ := prime_moment_of_band
  refine ⟨C * R, mul_pos hC (zero_lt_one.trans_le hr), ?_⟩
  intro s hs hs'
  have hsmall := tendsto_log_atTop.eventually
    (isLittleO_log_id_atTop.bound (show (0:ℝ) < 1/50 by norm_num))
  filter_upwards [hsup s hs hs', tendsto_log_atTop.eventually_ge_atTop (log 16),
    tendsto_log_atTop.eventually_ge_atTop 1, hsmall] with H hband hlarge hJ hv
  intro P hP T a J V k r hlow hhi hcase b hb
  have hp : 1 < (P:ℝ) := Nat.one_lt_cast.mpr hP
  have ha : 0 < a := log_pos hp
  have hj : 0 < J := zero_lt_one.trans_le hJ
  have h16 : 16 ≤ P := by
    have hlog : log 16 ≤ a := hlarge.trans
      (by linarith only [show J ≤ 0.51*a from (div_le_iff₀ ha).mp hhi, ha])
    exact_mod_cast (Real.log_le_log_iff (show (0:ℝ) < 16 by norm_num)
      (zero_lt_one.trans hp)).mp hlog
  have hthin : 0.4 ≤ 1/2-5*V/J := by
    have hx : V ≤ 1/50*J := by
      simpa only [id_eq, Real.norm_of_nonneg (log_nonneg hJ),
        Real.norm_of_nonneg (show 0 ≤ log H from hj.le)] using hv
    have : 5*V/J ≤ 1/10 := (div_le_iff₀ hj).mpr (by linarith only [hx])
    linarith only [this]
  have hrange : (k < 0.4 ∨ s < 1/2) ∧ (k ≤ 1/2-5*V/J ∨ H/V^5 ≤ √(P:ℝ)) := by
    rcases hcase with h | ⟨_, h, h'⟩ | ⟨_, h, h'⟩
    · exact ⟨.inl h, .inl (h.le.trans hthin)⟩
    · exact ⟨.inr h', .inl h⟩
    · exact ⟨.inr h', .inr h⟩
  obtain ⟨d⟩ := hband P h16 hlow hhi hrange.1 hrange.2
  exact hmoment P r T R (exp_pos _) d b hb

end ShellAnalysis
