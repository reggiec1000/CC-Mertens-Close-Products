import ShellAnalysis.Paper2Translate

/-! # Paper 2, §3.2. Quantitative growth from the overlap estimates

The bounds for F and the intersections each control the size of E+E
with a loss of X^15. The resulting X^45 loss for the overlap inequality
fits within the X^75 needed for the size of 3E−2E.
-/
namespace ShellAnalysis.Paper2
open Finset
open scoped Pointwise

theorem overlap_growth {q : ℕ} [NeZero q] {E F D : Finset (ZMod q)} {X N : ℝ}
    (hn : 0 < N) (hx : 1 ≤ X) (hfe : F ⊆ E) (hf : N ≤ X^12 * F.card)
    (hs : ((E+E).card:ℝ) ≤ X^3*N)
    (hi : ∀ d ∈ D, N ≤ X^12 * (E ∩ E.image (d * ·)).card) :
    (E.card:ℝ) ≤ X^3*N ∧ ((tripleDifference E).card:ℝ) ≤ X^75 * E.card ∧
      ∀ d ∈ D, (E ∩ E.image (d * ·)).Nonempty ∧
        ((image₂ (· + ·) E E).card:ℝ) * (image₂ (· - ·) E E).card ≤
          X^75 * E.card * (E ∩ E.image (d * ·)).card := by
  have hx₀ := zero_lt_one.trans_le hx
  have aux (S : Finset (ZMod q)) (hl : N ≤ X^12 * S.card) :
      S.Nonempty ∧ ((E+E).card:ℝ) ≤ (S.card:ℝ) * X^15 := by
    constructor
    · by_contra hempty
      rw [not_nonempty_iff_eq_empty.mp hempty, card_empty, Nat.cast_zero, mul_zero] at hl
      exact hn.not_ge hl
    · exact hs.trans ((mul_le_mul_of_nonneg_left hl
        (by positivity : 0 ≤ X^3)).trans_eq (by ring))
  have hE := hf.trans (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr (card_le_card hfe)) (by positivity))
  obtain ⟨he,hd⟩ := aux E hE
  obtain ⟨hdiff,htr⟩ := growth_of_doubling he hd
  refine ⟨(Nat.cast_le.mpr card_le_card_add_self).trans hs, htr.trans_eq (by ring), ?_⟩
  intro d hD
  obtain ⟨how,hb⟩ := aux _ (hi d hD)
  refine ⟨how, ?_⟩
  let W := E ∩ E.image (d * ·)
  calc
    _ ≤ W.card * X^15 * (E.card * (X^15)^2) :=
      mul_le_mul hb hdiff (Nat.cast_nonneg _) (by positivity)
    _ = X^45 * E.card * W.card := by ring
    _ ≤ X^75 * E.card * W.card := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ hx (by norm_num : (45:ℕ) ≤ 75)) (Nat.cast_nonneg _))
        (Nat.cast_nonneg _)

end ShellAnalysis.Paper2
