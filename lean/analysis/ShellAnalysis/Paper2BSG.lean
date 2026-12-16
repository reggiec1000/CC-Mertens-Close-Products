import ShellAnalysis.Paper2Dense
import ShellAnalysis.Paper2Popular
import ShellAnalysis.Paper2Common
import ShellAnalysis.Paper2Paths
import ShellAnalysis.Paper2Difference

/-! # Balog–Szemerédi–Gowers for finite subsets of the natural numbers

This is the form of Paper 2 Lemma 2.2 needed in §3.1. We use the graph
of popular sums and count four-edge paths. The deliberately crude
exponent 72 is absolute. The proof only requires a polynomial loss.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset Real
open scoped Pointwise

/-- The path estimate gives |A−A| ≤ 16384 M^9 |S|, where n = |S|. -/
private theorem path_cost {n M d p : ℝ} (hn : 0 < n) (hm : 0 < M)
    (hp : 0 ≤ p) (hP : p ≤ M*n)
    (h : d * (n/(4*M) * (n/(64*M^2))^2) ≤ p^4) :
    d ≤ 16384*M^9*n := by
  have he : n/(4*M) * (n/(64*M^2))^2 = n^3/(16384*M^5) := by
    field_simp
    ring
  rw [he, ← mul_div_assoc, div_le_iff₀ (by positivity : 0 < 16384*M^5)] at h
  apply (mul_le_mul_iff_left₀ (pow_pos hn 3)).mp
  calc
    _ ≤ _ := h
    _ ≤ (M*n)^4 * (16384*M^5) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp hP 4) (by positivity)
    _ = _ := by ring

/-- With M = 2L, the loss in the difference count is at most L^36.
The loss in retaining vertices is at most 8L. -/
private theorem absorb_cost {L : ℝ} (hL : 2 ≤ L) :
    65536*(2*L)^10 ≤ L^36 ∧ 4*(2*L) ≤ L^72 := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 := zero_lt_one.trans_le hL1
  have h : 2*L ≤ L^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hL hL0.le
  constructor
  · have h₁ := pow_le_pow_left₀ (by norm_num) hL 16
    norm_num at h₁
    refine (mul_le_mul h₁ (pow_le_pow_left₀ (by positivity) h 10)
      (by positivity) (by positivity)).trans_eq ?_
    ring
  · have h₁ := pow_le_pow_left₀ (by norm_num) hL 2
    norm_num at h₁
    refine (mul_le_mul h₁ h (by positivity) (by positivity)).trans ?_
    rw [← pow_add]
    exact pow_le_pow_right₀ hL1 (by decide)

/-- A polynomial Balog–Szemerédi–Gowers bound from the ordered
quadruple count used by both papers. No additional conjectural input. -/
theorem bsg72 : BSGAt 72 := by
  intro S hs L hL he
  obtain ⟨P,hP,hedges⟩ := popular_sums hs hL he
  let n := (S.card:ℝ)
  let M := 2*L
  have hn : 0 < n := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hl : 0 < L := by linarith
  have hm : 0 < M := by unfold M; positivity
  obtain ⟨V,hv,hd,hbad⟩ := dense_neighbourhood (S := S) (P := P) hn hm hedges
  have hvp : 0 < (V.card:ℝ) := pos_of_mul_pos_right (hn.trans_le hd) (by positivity)
  obtain ⟨A,has,ha,hgood⟩ := prune_neighbourhood hv hvp hbad
  have hap : 0 < (A.card:ℝ) := pos_of_mul_pos_right (hvp.trans_le ha) (by norm_num)
  have hA : A.Nonempty := card_pos.mp (Nat.cast_pos.mp hap)
  have hnA : n ≤ 4*M*A.card := by
    change n ≤ 2*M*V.card at hd
    linarith only [hd,mul_le_mul_of_nonneg_left ha hm.le]
  have hpaths : ((diffSet A).card:ℝ) * (n/(4*M) * (n/(64*M^2))^2) ≤ (P.card:ℝ)^4 := by
    apply path_count (S := S) (by positivity) (by positivity)
    intro x hx y hy
    apply (div_le_iff₀ (by positivity : 0 < 4*M)).mpr
    refine hd.trans ?_
    refine (mul_le_mul_of_nonneg_left (hgood x hx y hy)
      (show 0 ≤ 2*M by positivity)).trans_eq ?_
    unfold common n
    ring
  have hc := path_cost hn hm (Nat.cast_nonneg _) hP hpaths
  obtain ⟨hbig,hsmall⟩ := absorb_cost hL
  have hdiff : ((diffSet A).card:ℝ) ≤ A.card * L^36 := by
    calc
      _ ≤ 16384*M^9*n := hc
      _ ≤ 16384*M^9*(4*M*A.card) :=
        mul_le_mul_of_nonneg_left hnA (by positivity)
      _ = A.card * (65536*M^10) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hbig (Nat.cast_nonneg _)
  refine ⟨A,has,?_,?_⟩
  · rw [show (72:ℝ) = ((72:ℕ):ℝ) by norm_num, rpow_natCast, mul_comm]
    exact hnA.trans (mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg _))
  · have h := double_of_diff hA hdiff
    rw [show (72:ℝ) = ((72:ℕ):ℝ) by norm_num, rpow_natCast]
    rw [← pow_mul] at h
    exact h

end ShellAnalysis.Paper2
