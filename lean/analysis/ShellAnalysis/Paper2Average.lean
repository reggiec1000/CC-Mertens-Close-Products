import ShellAnalysis.Paper2Data

/-! # Paper 2 §3.1. Averaging over moduli and choosing a heavy vertex

The weight at a nonzero difference is controlled by divisors. The diagonal
needs its own estimate. For the choice of a heavy vertex we charge a light
vertex to half the total degree and charge a poor score to the other half.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real

/-- An ordered pair contributes the nonnegative distance of its entries. -/
def gapNat (p : ℕ × ℕ) := (p.1-p.2)+(p.2-p.1)

/-- Sum over moduli first. The diagonal costs only |S| times D. -/
theorem pair_total_le (B S : Finset ℕ) {M U D : ℝ} (w : ℕ → ℕ → ℝ)
    (hS : ∀ x ∈ S, (x:ℝ) ≤ M) (hu : 0 ≤ U)
    (hdiag : (∑ q ∈ B, w q 0) ≤ D)
    (hoff : ∀ t : ℕ, 0 < t → (t:ℝ) ≤ M → (∑ q ∈ B, w q t) ≤ U) :
    (∑ q ∈ B, ∑ p ∈ S ×ˢ S, w q (gapNat p)) ≤ (S.card:ℝ)^2 * U + S.card * D := by
  rw [sum_comm, sum_product]
  calc
    _ ≤ ∑ x ∈ S, ∑ y ∈ S, (U + if y = x then D else 0) := by
      refine sum_le_sum fun x hx => sum_le_sum fun y hy => ?_
      by_cases he : y = x
      · subst y
        simpa [gapNat] using hdiag.trans (le_add_of_nonneg_left hu)
      · rw [ite_eq_right he, add_zero]
        have ht : 0 < gapNat (x,y) := by simp only [gapNat]; omega
        refine hoff _ ht ?_
        have hm : gapNat (x,y) ≤ max x y := by simp only [gapNat]; omega
        exact (Nat.cast_le.mpr hm).trans (by
          rw [Nat.cast_max]
          exact max_le (hS x hx) (hS y hy))
    _ = _ := by
      simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
      have hd (x : ℕ) (hx : x ∈ S) : (∑ y ∈ S, if y = x then D else 0) = D := by
        simp [hx]
      rw [sum_congr rfl hd, sum_const, nsmul_eq_mul]
      ring

/-- A single q has at least half the average degree and a controlled
score. R pays for the loss in the number of chosen edges. -/
theorem heavy_choice {B : Finset ℕ} (d s : ℕ → ℝ) {N H A R : ℝ}
    (hB : (B.card:ℝ) = N) (hn : 0 < N) (hh : 0 < H) (hr : 0 < R)
    (hsize : N*H ≤ A*R) (hd : ∀ q ∈ B, d q ≤ H) (hs : ∀ q ∈ B, 0 ≤ s q)
    (hedges : ∑ q ∈ B, d q = A) (hscore : ∑ q ∈ B, s q ≤ 6*N*R^2) :
    ∃ q ∈ B, A ≤ 2*N*d q ∧ s q ≤ 12*R^3 := by
  have hne : B.Nonempty := card_pos.mp (Nat.cast_pos (α := ℝ) |>.mp (hB.symm ▸ hn))
  have ha : 0 < A := pos_of_mul_pos_left ((mul_pos hn hh).trans_le hsize) hr.le
  by_contra! bad
  have hstrict (q : ℕ) (hq : q ∈ B) :
      12*R^3 * (2*N*d q) < 12*R^3*A + 2*N*H*s q := by
    rcases lt_or_ge (2*N*d q) A with h|h
    · exact lt_add_of_lt_of_nonneg (mul_lt_mul_of_pos_left h (by positivity))
        (mul_nonneg (by positivity) (hs q hq))
    · have h₁ := mul_lt_mul_of_pos_left (bad q hq h) (show 0 < 2*N*H by positivity)
      have h₂ := mul_le_mul_of_nonneg_left (hd q hq) (show 0 ≤ 12*R^3*(2*N) by positivity)
      linarith only [h₁,h₂,show 0 < 12*R^3*A by positivity]
  have hsum := sum_lt_sum_of_nonempty hne hstrict
  rw [← mul_sum, ← mul_sum, hedges, sum_add_distrib, sum_const, nsmul_eq_mul,
      hB, ← mul_sum] at hsum
  have h₁ := mul_le_mul_of_nonneg_left hscore (show 0 ≤ 2*N*H by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hsize (show 0 ≤ 12*N*R^2 by positivity)
  linarith only [hsum,h₁,h₂]

end ShellAnalysis.Paper2
