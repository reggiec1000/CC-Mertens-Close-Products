import ShellAnalysis.Paper2Data
import Mathlib.NumberTheory.Divisors

/-!
# Paper 2 §3.1, off-diagonal bounds for a fixed positive difference

Grouping the moduli q by gcd(q,t) makes the cost of each divisor at most A.
A congruence with difference t can hold only at a modulus dividing t.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real

theorem gcd_offdiag {B : Finset ℕ} {t : ℕ} {M A L l : ℝ}
    (ht : 0 < t) (htM : (t:ℝ) ≤ M) (hL : (t.divisors.card:ℝ) ≤ L) (ha : 0 ≤ A)
    (hmul : ∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ M →
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ A * (d:ℝ)^(-l)) :
    ∑ q ∈ B, (Nat.gcd q t:ℝ)^l ≤ A * L := by
  have hdvd : ∀ q ∈ B, Nat.gcd q t ∈ t.divisors :=
    fun q _ => Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right q t, ht.ne'⟩
  rw [← sum_fiberwise_of_maps_to (g := fun q => Nat.gcd q t) hdvd]
  calc
    _ ≤ ∑ _d ∈ t.divisors, A := by
      refine sum_le_sum fun d hd => ?_
      have hdpos := Nat.pos_of_mem_divisors hd
      have hdM : (d:ℝ) ≤ M :=
        (Nat.cast_le.mpr (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors hd))).trans htM
      have hsub : (B.filter fun q => Nat.gcd q t = d) ⊆ (B.filter fun q => d ∣ q) := by
        intro q hq
        obtain ⟨hqB, heq⟩ := mem_filter.mp hq
        exact mem_filter.mpr ⟨hqB, heq ▸ Nat.gcd_dvd_left q t⟩
      have hc := (Nat.cast_le.mpr (card_le_card hsub)).trans (hmul d hdpos hdM)
      have hd0 : 0 < (d:ℝ) := Nat.cast_pos.mpr hdpos
      calc
        _ = ∑ _q ∈ B.filter (fun q => Nat.gcd q t = d), (d:ℝ)^l := by
          refine sum_congr rfl fun q hq => ?_
          rw [(mem_filter.mp hq).2]
        _ ≤ A * (d:ℝ)^(-l) * (d:ℝ)^l := by
          rw [sum_const, nsmul_eq_mul]
          exact mul_le_mul_of_nonneg_right hc (by positivity)
        _ = A := by rw [mul_assoc, ← rpow_add hd0, neg_add_cancel, rpow_zero, mul_one]
    _ ≤ A * L := by
      rw [sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_left hL ha

theorem div_offdiag {B : Finset ℕ} {t : ℕ} {L : ℝ}
    (_hB : ∀ b ∈ B, 1 ≤ b) (ht : 0 < t) (hL : (t.divisors.card:ℝ) ≤ L) :
    (∑ q ∈ B, if q ∣ t then (1:ℝ) else 0) ≤ L := by
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hL
  exact fun q hq => Nat.mem_divisors.mpr ⟨(mem_filter.mp hq).2, ht.ne'⟩

end ShellAnalysis.Paper2
