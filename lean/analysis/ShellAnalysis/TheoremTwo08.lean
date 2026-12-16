import ShellAnalysis.LowerMoment08
import ShellAnalysis.CriticalIntegral08

/-! # Paper 1, Theorem 2 and the order of the Mertens bound

Theorem 2 uses the sum-product and multiplicative large-sieve
statements below as hypotheses. Both ranges of k use the original
prime sum and share one allowance and one constant. The final two
applications also need RH and the stated majorant.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter ShellAnalysis.Paper2

/-- Paper 1, Lemma 2.3. One absolute constant works for every block,
length and choice of complex coefficients. -/
def MultiplicativeLargeSieve : Prop := ∃ C : ℝ, 0 < C ∧ LargeSieveAt C

theorem lower_nearby (hls : MultiplicativeLargeSieve) : LowerNearby := by
  obtain ⟨C,hc,hs⟩ := hls
  refine ⟨1/100,2*(2*C+2)*300,by norm_num,by positivity,?_⟩
  filter_upwards [lower_eventually] with T h
  intro H J P R E k r hp hk hk' hR _ hz he
  have s := h (log P) (log_pos hp) hk hk'.le
  have hmem (p : ℕ) (h : p ∈ primesBetween R P) :
      Nat.Prime p ∧ exp (log P*(1-4/J)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (log P) := by
    obtain ⟨hpr,hl,hu⟩ := actual_primes hp p h
    rw [← rpow_def_of_pos (zero_lt_one.trans hp),exp_log (zero_lt_one.trans hp)]
    exact ⟨hpr,hR.trans hl.le,hu⟩
  have he' : E ≤ k*H/100 := by linarith only [he]
  exact lower_pairs s hc hs hmem hz he'

/-- The full range 1/J ≤ k ≤ 3/5 and a fixed positive allowance δ k H. -/
theorem theorem2 (hB : Bourgain) (hls : MultiplicativeLargeSieve) : Theorem2 :=
  theorem2_of_lower hB (lower_nearby hls)

/-- Order in Remark 1(a), without a prescribed leading constant. -/
theorem mertens_of_external (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hB : Bourgain) (hls : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ √x * exp (C * (√(log x) / (log (log x))^(3/2:ℝ))) :=
  mertens_order rh hz (theorem2 hB hls)

/-- The corresponding dyadic order in Appendix B. -/
theorem dyadic_of_external (rh : RiemannHypothesis) (hz : ZetaMajorant)
    (hB : Bourgain) (hls : MultiplicativeLargeSieve) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop,
      V07.shellDyadic N ≤ exp (C * (√(log N) / (log (log N))^(3/2:ℝ))) :=
  dyadic_order rh hz (theorem2 hB hls)

end ShellAnalysis.V08
