import ShellAnalysis.HighPoly
import ShellAnalysis.HighRange
import ShellAnalysis.HighCost

/-! Select a long moment only when the normalized polynomial can exceed
its threshold. The number of pieces is charged before the moment bound. -/
noncomputable section
namespace ShellAnalysis
open Real Filter Shell.Examples

theorem top_coeff {K a m J V : ℝ} (hk : 0 < K) (ha : 0 < a)
    (hj : 0 < J) (hv : 1 ≤ V) (hu : log m ≤ J) {β : ℕ → ℂ}
    (h : PrimeCoeffBound K (log m) a β) (p : ℕ) (hp : p ∈ primeCutoff a)
    (hb : a * (1-100*V/J) < log p) : ‖β p‖ ≤ 101*K*V := by
  obtain ⟨hpr, hp'⟩ := mem_primeCutoff.mp hp
  have hy := div_nonneg (log_natCast_nonneg p) ha.le
  have hy' : log p / a ≤ 1 :=
    (div_le_one ha).mpr ((log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hp')
  have hs : 1-log p/a ≤ 100*V/J := by
    have hx : 1-100*V/J < log p/a := (lt_div_iff₀ ha).mpr (by linarith)
    linarith
  have hz : log m*(log p/a) ≤ J :=
    (mul_le_mul_of_nonneg_right hu hy).trans (mul_le_of_le_one_right hj.le hy')
  have hz' := mul_le_mul hz hs (sub_nonneg.mpr hy') hj.le
  rw [mul_div_cancel₀ _ hj.ne'] at hz'
  refine (h p hp).trans ?_
  linarith only [mul_le_mul_of_nonneg_left hz' hk.le, mul_le_mul_of_nonneg_left hv hk.le]

private theorem allocation {K m V C x : ℝ} {n : ℕ}
    (hk : 0 < K) (hm : 0 < m) (hv : 0 < V) (hx : 0 < x)
    (hn : (n:ℝ) ≤ 1600*V*x) (hc : 3200*101*K ≤ C) :
    (n:ℝ) * (101*K*V) * (m / (C*V^2*x)) ≤ m/2 := by
  have hc' : 0 < C := lt_of_lt_of_le (by positivity) hc
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by norm_num)]
  linarith only [mul_le_mul_of_nonneg_right hn (show 0 ≤ 101*K*V*m*2 by positivity),
    mul_le_mul_of_nonneg_right hc (show 0 ≤ m*V^2*x by positivity)]

theorem dyadic_piece {A K C H m R s B : ℝ} {n P : ℕ}
    (h : HighRange C H) (ha : 0 < A) (hk : 0 < K) (hm : 0 < m)
    (hr : 1 ≤ R) (hc : 12 * max A 1 * R ≤ C) (hc' : 3200*101*K ≤ C)
    (hp : 16 ≤ P) (hl : H / (log H)^(3/2:ℝ) ≤ m)
    (hl' : (H/m)/4 ≤ log P) (hu : log P ≤ H/m)
    (hn : (n:ℝ) ≤ 1600*log (log H)*(log P/log H))
    (hs : s < 1/2) (hsup : BandSupply H s R) (hbig : BandSupply H 2 R)
    {z : ℕ → ℂ} (hz : ∀ p ∈ primes P, ‖z p‖ ≤ 1)
    (hb : 0 ≤ B)
    (hcost :
      let J := log H
      let V := log J
      let t := if J/log P < 0.4 then (2:ℝ) else s
      let r := ⌊(1+t*V/J)*H/log P⌋₊
      ((r.factorial:ℝ) * (C/log P)^r) / (m / (C*V^2*(log P/J)))^(2*r) ≤ B) :
    Hit A (exp H) B
      (fun t => m/2 < (n:ℝ) * (101*K*log (log H) * ‖poly P (scaled z) t‖)) := by
  have hp1 : 1 < (P:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hj := log_pos h.hh
  have hv := zero_lt_one.trans_le h.hv
  have ha' := log_pos hp1
  have hc₀ := h.hc
  have hr₀ := zero_lt_one.trans_le hr
  let u := m / (C*log (log H)^2*(log P/log H))
  have hu₀ : 0 < u := by unfold u; positivity
  have detect : ∀ t, m/2 < (n:ℝ) * (101*K*log (log H) * ‖poly P (scaled z) t‖) →
      u < ‖poly P (scaled z) t‖ := by
    intro t ht
    rw [← mul_assoc] at ht
    by_contra! ht'
    exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left ht' (by positivity)).trans
      (allocation hk hm hv (div_pos ha' hj) hn hc'))) ht
  by_cases he : u < 24 * √(P:ℝ) / log P
  · obtain ⟨d⟩ := h.reach hp hm hl hl' hu he hs hsup hbig
    refine Hit.single (Piece.long P _ R d z hz) hu₀ detect (le_trans ?_ hcost)
    dsimp only [u]
    gcongr
  · exact Hit.impossible hb (fun t ht => he ((detect t ht).trans_le (poly_size hp hz t)))

end ShellAnalysis
