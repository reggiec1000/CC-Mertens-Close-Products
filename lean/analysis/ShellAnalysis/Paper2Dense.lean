import ShellAnalysis.Paper2Energy
import Mathlib.Algebra.Group.Pointwise.Finset.Basic

/-! # The high energy input to Paper 2 §3.1

BSGAt states the Balog–Szemerédi–Gowers implication with a polynomial
loss proved in Paper2BSG. The parameter L is at least 2, so absolute constants
can be absorbed into the exponent. It concerns an arbitrary finite set
of natural numbers and contains no assertion about products or moduli.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real
open scoped Pointwise

def BSGAt (c : ℝ) : Prop :=
  ∀ S : Finset ℕ, S.Nonempty → ∀ L : ℝ, 2 ≤ L →
    (S.card:ℝ)^3 ≤ V07.energy S * L →
    ∃ A ⊆ S, (S.card:ℝ) ≤ A.card * L^c ∧ ((A+A).card:ℝ) ≤ A.card * L^c

/-- Convert energy on scale Y to density on scale Y. This also
checks the normalization before and after applying BSGAt. -/
theorem dense_doubling {c Y L : ℝ} {S : Finset ℕ} (hBSG : BSGAt c)
    (hy : 0 < Y) (hL : 2 ≤ L) (hs : (S.card:ℝ) ≤ Y)
    (he : Y^3 ≤ V07.energy S * L) :
    ∃ A ⊆ S, A.Nonempty ∧ Y ≤ A.card * (L^c * L) ∧
      ((A+A).card:ℝ) ≤ A.card * L^c := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  have hc : Y ≤ S.card * L := by
    by_contra! h
    have h₁ := pow_lt_pow_left₀ h (by positivity) (by decide : (3:ℕ) ≠ 0)
    rw [mul_pow] at h₁
    have h₂ := (mul_le_mul_of_nonneg_right (energy_le_cube S) hL0.le).trans
      (mul_le_mul_of_nonneg_left (le_self_pow₀ hL1 (by decide : 3 ≠ 0)) (by positivity))
    exact (not_lt_of_ge (he.trans h₂)) h₁
  have hpos : 0 < (S.card:ℝ) := pos_of_mul_pos_left (hy.trans_le hc) hL0.le
  obtain ⟨A,has,ha,hadd⟩ := hBSG S (card_pos.mp (Nat.cast_pos.mp hpos)) L hL
    ((pow_le_pow_left₀ (Nat.cast_nonneg _) hs 3).trans he)
  have hapos : 0 < (A.card:ℝ) := pos_of_mul_pos_left (hpos.trans_le ha) (by positivity)
  refine ⟨A,has,card_pos.mp (Nat.cast_pos.mp hapos),?_,hadd⟩
  rw [← mul_assoc]
  exact hc.trans (mul_le_mul_of_nonneg_right ha hL0.le)

/-- Losses for |A| and |3A| given an energy loss of N^δ. -/
theorem dense_exponents {c ε N δ : ℝ} (hc : 1 ≤ c) (he : 0 < ε)
    (hN : 1 ≤ N) (hδ : δ = ε / (4*(c+1))) :
    0 < δ ∧ δ ≤ ε/4 ∧ (N^δ)^c * N^δ = N^(ε/4) ∧ ((N^δ)^c)^3 ≤ N^ε := by
  have hc0 := zero_lt_one.trans_le hc
  have hn := zero_lt_one.trans_le hN
  have hd : 0 < δ := hδ.symm ▸ (by positivity : 0 < ε/(4*(c+1)))
  have heq := (eq_div_iff (by positivity : 4*(c+1) ≠ 0)).mp hδ
  have hde : δ*c + δ = ε/4 := by linarith only [heq]
  refine ⟨hd,by linarith only [hde,mul_pos hd hc0],?_,?_⟩
  · rw [← rpow_mul hn.le, ← rpow_add hn, hde]
  · rw [← rpow_mul hn.le, ← rpow_mul_natCast hn.le]
    apply rpow_le_rpow_of_exponent_le hN
    push_cast
    linarith only [hde,he,hd]

end ShellAnalysis.Paper2
