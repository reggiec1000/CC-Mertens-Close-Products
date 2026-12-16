import ShellAnalysis.SharpTail08
import ShellAnalysis.Markov

/-! # Paper 1, §6.3. Exceptional mass away from the edge -/
namespace ShellAnalysis.V08
open MeasureTheory Real Set

/-- The exponent reserve m pays for the union over at most exp m pieces.
The thresholds and moment orders may vary independently across pieces. -/
theorem away_mass {n : ℕ} {T m ρ rate : ℝ} (ht : 0 < T)
    (P : Fin n → ℝ → ℂ) (a b : Fin n → ℝ) (k : Fin n → ℕ)
    (ha : ∀ i, 0 < a i) (hs : (∑ i, a i) ≤ ρ*m/2)
    (hcont : ∀ i, Continuous (P i))
    (hmom : ∀ i, (∫ t in Icc T (2*T), ‖P i t‖^(2*k i)) / T ≤ b i)
    (hcost : ∀ i, b i ≤ (a i)^(2*k i) * exp (-(rate+m))) (hn : (n:ℝ) ≤ exp m) :
    (volume.restrict (Icc T (2*T))).real {t | ρ*m/2 < ‖∑ i, P i t‖} ≤ T * exp (-rate) := by
  refine tail_union ht (fun t => ‖∑ i, P i t‖) Finset.univ P a b k
    (fun i _ => ha i) (fun i _ => hcont i) (fun i _ => hmom i) ?_ ?_
  · intro t _ hlarge
    by_contra! h
    exact hlarge.not_ge ((norm_sum_le _ _).trans ((Finset.sum_le_sum h).trans hs))
  · have hpiece (i : Fin n) : b i / (a i)^(2*k i) ≤ exp (-(rate+m)) := by
      rw [div_le_iff₀ (pow_pos (ha i) _), mul_comm]
      exact hcost i
    refine (Finset.sum_le_sum (fun i _ => hpiece i)).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right hn (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show m + -(rate+m) = -rate by ring]

end ShellAnalysis.V08
