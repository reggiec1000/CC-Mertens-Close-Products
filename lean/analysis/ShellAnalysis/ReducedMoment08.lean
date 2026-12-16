import ShellAnalysis.CoprimePairs08
import ShellAnalysis.ResidueMoment08

/-! # Paper 1, §4.1. Sum the congruences over both signs and all moduli -/
noncomputable section
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

theorem coprime_moment (ps : Finset ℕ) (u : ℕ) {J D : ℝ}
    (hj : 0 < J) (hD : 0 ≤ D) (M : Finset ℕ)
    (hm : ∀ d ∈ M, 0 < d) (hc : ∀ m ∈ bandProducts ps u, ∃ d ∈ M, d ∣ m) :
    coprimeWeight ps u D ≤ (2*D) * ((1/J)^u * bandMoment ps M J u) := by
  let Q (t : ℤ) (d b : ℕ) :=
    if (b:ZMod d) = (t:ZMod d) ∧ Nat.Coprime b d then bandCoefficient ps 1 u b else 0
  have hr (b : ℕ) :
      bandCoefficient ps 1 u b * ((coprimeNeighbours ps u D b).card:ℝ) ≤
      ∑ t ∈ signedOffsets D, ∑ d ∈ M, Q t d b := by
    refine (mul_le_mul_of_nonneg_left (coprime_row ps u D M hc b)
      (bandCoefficient_nonneg ps zero_le_one u b)).trans_eq ?_
    simp only [Q, mul_sum, mul_ite, mul_one, mul_zero]
  have hn : 0 ≤ bandMoment ps M J u := by
    unfold bandMoment
    exact sum_nonneg fun d _ => mul_nonneg (by positivity)
      (sum_nonneg fun χ _ => by positivity)
  calc
    _ ≤ ∑ b ∈ bandProducts ps u, ∑ t ∈ signedOffsets D, ∑ d ∈ M, Q t d b :=
      sum_le_sum fun b _ => hr b
    _ ≤ ∑ _ ∈ signedOffsets D, (1/J)^u * bandMoment ps M J u := by
      rw [sum_comm]
      refine sum_le_sum fun t _ => ?_
      rw [sum_comm, bandMoment, mul_sum]
      exact sum_le_sum fun d hd => residue_moment ps u hj (hm d hd) t
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (offsets_card hD) (by positivity)

end ShellAnalysis.V08
