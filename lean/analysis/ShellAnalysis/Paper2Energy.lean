import ShellAnalysis.Paper2Data

/-! # The cost of omitting a small initial segment

In §4 we can avoid fourth-root norms. Fixing any three entries in the
additive equation determines the fourth. We charge each discarded
quadruple to one of its small entries, allowing repeated charges.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V07

private def hit (p q : ℕ × ℕ) : ℝ :=
  if p.1 + q.2 = p.2 + q.1 then 1 else 0

private theorem hit_pos (p q : ℕ × ℕ) : 0 ≤ hit p q := by
  unfold hit
  split <;> norm_num

private theorem row_le (A : Finset ℕ) (p : ℕ × ℕ) :
    (∑ q ∈ A ×ˢ A, hit p q) ≤ (A.card:ℝ) := by
  let T := (A ×ˢ A).filter fun q => p.1 + q.2 = p.2 + q.1
  have h : T.card ≤ A.card := by
    apply card_le_card_of_injOn Prod.fst
    · exact fun _ hq => (mem_product.mp (mem_filter.mp hq).1).1
    · intro u hu v hv he
      have hu' := (mem_filter.mp hu).2
      have hv' := (mem_filter.mp hv).2
      exact Prod.ext he (by omega)
  unfold hit
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  exact Nat.cast_le.mpr h

theorem energy_le_cube (A : Finset ℕ) : energy A ≤ (A.card:ℝ)^3 := by
  refine (sum_le_sum (s := A ×ˢ A) (fun p _ => row_le A p)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul, card_product, Nat.cast_mul]
  ring

theorem energy_mono {A B : Finset ℕ} (h : A ⊆ B) : energy A ≤ energy B := by
  have hp : A ×ˢ A ⊆ B ×ˢ B := product_subset_product h h
  change (∑ p ∈ A ×ˢ A, ∑ q ∈ A ×ˢ A, hit p q) ≤
    ∑ p ∈ B ×ˢ B, ∑ q ∈ B ×ˢ B, hit p q
  exact (sum_le_sum (s := A ×ˢ A) (fun p _ =>
    sum_le_sum_of_subset_of_nonneg hp fun q _ _ => hit_pos p q)).trans
    (sum_le_sum_of_subset_of_nonneg hp fun p _ _ =>
      sum_nonneg fun q _ => hit_pos p q)

theorem energy_remove {A B : Finset ℕ} (h : B ⊆ A) :
    energy A ≤ energy B + 4 * ((A \ B).card:ℝ) * (A.card:ℝ)^2 := by
  let S := A ×ˢ A
  let T := B ×ˢ B
  let D := S \ T
  have ht : T ⊆ S := product_subset_product h h
  have hrow (U : Finset (ℕ × ℕ)) (hu : U ⊆ S) :
      (∑ p ∈ D, ∑ q ∈ U, hit p q) ≤ (D.card:ℝ)*A.card := by
    have hbound (p : ℕ × ℕ) : (∑ q ∈ U, hit p q) ≤ (A.card:ℝ) :=
      (sum_le_sum_of_subset_of_nonneg hu fun q _ _ => hit_pos p q).trans (row_le A p)
    simpa only [sum_const,nsmul_eq_mul] using sum_le_sum (s := D) fun p _ => hbound p
  have hswap : (∑ p ∈ T, ∑ q ∈ D, hit p q) = ∑ q ∈ D, ∑ p ∈ T, hit q p := by
    rw [sum_comm]
    apply sum_congr rfl
    intro q _
    apply sum_congr rfl
    intro p _
    unfold hit
    split <;> split <;> first | rfl | omega
  have hsplit : energy A =
      (∑ p ∈ D, ∑ q ∈ S, hit p q) + ((∑ p ∈ T, ∑ q ∈ D, hit p q) + energy B) := by
    change (∑ p ∈ S, ∑ q ∈ S, hit p q) = _ + (_ + ∑ p ∈ T, ∑ q ∈ T, hit p q)
    rw [← sum_add_distrib]
    simp only [D, sum_sdiff ht]
  have hcard : (D.card:ℝ) = ((A \ B).card:ℝ) * (A.card + (B.card:ℝ)) := by
    rw [show D = S \ T from rfl, card_sdiff_of_subset ht,
      Nat.cast_sub (card_le_card ht), card_sdiff_of_subset h, Nat.cast_sub (card_le_card h)]
    simp only [S,T,card_product,Nat.cast_mul]
    ring
  have hcost : (D.card:ℝ) * A.card ≤ 2 * ((A \ B).card:ℝ) * (A.card:ℝ)^2 := by
    rw [hcard]
    have hh : (B.card:ℝ) ≤ A.card := Nat.cast_le.mpr (card_le_card h)
    nlinarith only [mul_le_mul_of_nonneg_left hh
      (by positivity : 0 ≤ ((A \ B).card:ℝ) * A.card)]
  rw [hsplit, hswap]
  linarith only [hrow S (Subset.rfl),hrow T ht,hcost]

end ShellAnalysis.Paper2
