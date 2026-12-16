import ShellAnalysis.BandSizes
import ShellAnalysis.BandRounding
import ShellAnalysis.BandDecay

/-!
# Uniform choices for the fixed-modulus moment

All the integer size tests and logarithmic savings hold simultaneously
for every sufficiently large H and every allowed band. In particular
the threshold for H precedes the choice of P.
-/

open Real Filter

namespace ShellAnalysis

namespace BandParams.Choice

variable {δ H J V s : ℝ} {P r ℓ v D : ℕ}

private theorem tests (q : Choice δ H J V (log (P:ℝ)) s r ℓ v D) (hp : 1 < P) :
    Shell.Sizes.Tests P (2*P) r ℓ v D := by
  have hp' : 0 < (P:ℝ) := zero_lt_one.trans (Nat.one_lt_cast.mpr hp)
  have hd : 0 < (D:ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr q.dPos)
  have ha := q.toGrowth.posa
  constructor
  · have hm : ((max ℓ (2*v) : ℕ):ℝ) ≤ 2*(ℓ:ℝ) := by
      have hv := q.vle
      exact_mod_cast (show max ℓ (2*v) ≤ 2*ℓ by omega)
    have hroom : 0 ≤ (1-δ)*H :=
      mul_nonneg (by linarith only [q.hd']) q.toGrowth.posH.le
    have hr : (2:ℝ)^r * D * (P:ℝ)^(max ℓ (2*v)) ≤ (P:ℝ)^r := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_mul (by positivity) hd.ne',
        log_pow, log_pow, log_pow]
      linarith only [q.room, hroom, mul_le_mul_of_nonneg_right hm ha.le]
    exact_mod_cast hr
  · have hs : (2:ℝ)^ℓ * (2*(P:ℝ))^v ≤ (P:ℝ)^ℓ := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        log_mul (by positivity) (by positivity), log_pow, log_pow, log_pow,
        log_mul (by norm_num) hp'.ne']
      exact q.cut
    exact le_trans (show 2^ℓ * (2*P)^v ≤ P^ℓ by exact_mod_cast hs)
      (Nat.pow_le_pow_left (Nat.le_succ P) _)

private theorem residual (q : Choice δ H J V (log (P:ℝ)) s r ℓ v D) (hp : 1 < P)
    (j u : ℕ) (hlen : j+u = r) (hg : P^j ≤ 2^j*D) :
    (1-δ)*H ≤ (↑(u-2*v):ℝ) * log (P:ℝ) := by
  have hp' : 0 < (P:ℝ) := zero_lt_one.trans (Nat.one_lt_cast.mpr hp)
  have hd : 0 < (D:ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr q.dPos)
  have hju : (j:ℝ) + u = r := by exact_mod_cast hlen
  have hj : (j:ℝ) ≤ r := by linarith only [hju, Nat.cast_nonneg (α := ℝ) u]
  have hgj := Real.log_le_log (show 0 < (P:ℝ)^j by positivity)
    (show (P:ℝ)^j ≤ (2:ℝ)^j*D by exact_mod_cast hg)
  rw [log_pow, log_mul (by positivity) hd.ne', log_pow] at hgj
  have hsurv := ((q.tests hp).survive hp hlen hg).2
  rw [Nat.cast_sub hsurv, Nat.cast_mul, Nat.cast_ofNat]
  linarith only [q.room, hgj, mul_le_mul_of_nonneg_right hj
    (Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)),
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr q.vle) q.toGrowth.posa.le,
    congrArg (fun x : ℝ => x * log (P:ℝ)) hju]

theorem finish (q : Choice δ H (log H) (log (log H)) (log (P:ℝ)) s r ℓ v D)
    (hp : 1 < P) (hm : s < 1/2 → s + 6*δ ≤ 1/2)
    (hk : log H/log P < 0.4 ∨ s < 1/2)
    (hcut : log H/log P ≤ 1/2 - 5*log (log H)/log H ∨
      H/(log (log H))^5 ≤ √(P:ℝ)) :
    BandSizes H P r ℓ v D := by
  have hp' : 0 < (P:ℝ) := zero_lt_one.trans (Nat.one_lt_cast.mpr hp)
  have hd : 0 < (D:ℝ) := zero_lt_one.trans_le (Nat.one_le_cast.mpr q.dPos)
  have hr : (1:ℝ) ≤ r := q.hJ.trans (q.low.trans q.a_le)
  refine ⟨hp, Nat.one_le_cast.mp hr, q.hH, q.dPos, ?_, q.tests hp, q.ell_le,
    ?_, q.short_order, ?_, q.principal, ?_⟩
  · rw [← Real.log_le_log_iff (by positivity) (by positivity), log_pow,
      log_mul (exp_pos _).ne' hd.ne', log_exp]
    exact q.rHigh.trans (add_le_add_right q.dLow _)
  · rw [div_le_iff₀ q.toGrowth.posa, mul_assoc]
    exact q.order
  · linarith only [q.slack, q.a_le, Nat.cast_le (α := ℝ) |>.mpr q.ell_le, hr]
  · intro j u hlen hg
    exact q.toGrowth.decay q.hs q.hs' rfl rfl rfl q.lHigh hm hk hcut
      (q.residual hp j u hlen hg) q.dHigh

end BandParams.Choice

/-- The order is exactly that of Proposition 3.1. The auxiliary integers
can be chosen simultaneously for all the finite estimates in §3.4. -/
theorem eventually_band_sizes (s : ℝ) (hs : 0 < s) (hs' : s ≤ 2) :
    ∀ᶠ H : ℝ in atTop, ∀ P : ℕ, 16 ≤ P →
      let a := log (P:ℝ)
      let J := log H
      let V := log J
      let k := J/a
      1/(2*√J) ≤ k → k ≤ 0.51 → (k < 0.4 ∨ s < 1/2) →
      (k ≤ 1/2-5*V/J ∨ H/V^5 ≤ √(P:ℝ)) →
      ∃ ℓ v D : ℕ, BandSizes H P ⌊(1+s*V/J)*H/a⌋₊ ℓ v D := by
  obtain ⟨δ, hd, hd', hm⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/10 ∧ (s < 1/2 → s + 6*δ ≤ 1/2) := by
    by_cases h : s < 1/2
    · exact ⟨(1/2 - s)/6, by linarith, by linarith, by intro; linarith⟩
    · exact ⟨1/10, by norm_num, le_rfl, fun h' => (h h').elim⟩
  filter_upwards [BandParams.eventual_growth hd hd'] with H h
  intro P hP
  dsimp only
  intro hlo hhi hk hcut
  have hp : 1 < P := by omega
  have g := h (log P) (log_pos (Nat.one_lt_cast.mpr hp)) hlo hhi
  obtain ⟨ℓ, v, D, q⟩ := g.choose hs hs'
  exact ⟨ℓ, v, D, q.finish hp hm hk hcut⟩

end ShellAnalysis
