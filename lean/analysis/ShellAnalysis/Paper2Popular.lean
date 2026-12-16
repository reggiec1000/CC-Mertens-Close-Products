import ShellAnalysis.Paper2Energy

/-!
# Paper 2, §3.1. Extracting popular sums

An additive quadruple can be counted by fixing its first sum and asking
how many ordered pairs have that sum. Keep sums with at least |S|/(2L)
representations. They carry at least half the guaranteed energy.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

private def total (p : ℕ × ℕ) : ℕ := p.1 + p.2

private def multiplicity (S : Finset ℕ) (n : ℕ) : ℝ :=
  ((S ×ˢ S).filter fun p => total p = n).card

private theorem multiplicity_le (S : Finset ℕ) (n : ℕ) :
    multiplicity S n ≤ (S.card : ℝ) := by
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn Prod.fst
  · exact fun _ h => (mem_product.mp (mem_filter.mp h).1).1
  · intro p hp q hq h
    have hp' := (mem_filter.mp hp).2
    have hq' := (mem_filter.mp hq).2
    unfold total at hp' hq'
    exact Prod.ext h (by omega)

private theorem energy_by_sum (S : Finset ℕ) :
    V07.energy S = ∑ p ∈ S ×ˢ S, multiplicity S (total p) := by
  have hm (n : ℕ) :
      multiplicity S n = ∑ p ∈ S ×ˢ S, if n = total p then (1:ℝ) else 0 := by
    simp_rw [eq_comm (a := n) (b := total _)]
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rfl
  simp only [V07.energy, hm, sum_product, total]
  refine sum_congr rfl fun x _ => ?_
  have hswap (u : ℕ) :
      (∑ v ∈ S, ∑ y ∈ S, if x + y = u + v then (1:ℝ) else 0) =
        ∑ y ∈ S, ∑ v ∈ S, if x + y = u + v then (1:ℝ) else 0 := sum_comm
  simp_rw [hswap]
  rw [sum_comm]
  rfl

theorem popular_sums {S : Finset ℕ} {L : ℝ} (hs : S.Nonempty) (hL : 2 ≤ L)
    (he : (S.card:ℝ)^3 ≤ V07.energy S * L) :
    ∃ P : Finset ℕ, (P.card:ℝ) ≤ (2*L)*S.card ∧
      (S.card:ℝ)^2 ≤ (2*L) * ∑ x ∈ S, ((S.filter fun y => x+y ∈ P).card:ℝ) := by
  classical
  have hn : 0 < (S.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hs)
  have hl : 0 < L := by linarith
  let T := (S ×ˢ S).image total
  let P := T.filter fun t => (S.card:ℝ) ≤ 2*L*multiplicity S t
  have hsum : ∑ t ∈ T, multiplicity S t = (S.card:ℝ)^2 := by
    have h := sum_fiberwise_of_maps_to (s := S ×ˢ S) (t := T)
      (fun _ h => mem_image_of_mem total h) (fun _ => (1:ℝ))
    simpa only [multiplicity, sum_const, nsmul_eq_mul, mul_one, card_product,
      Nat.cast_mul, sq] using h
  refine ⟨P, ?_, ?_⟩
  · have hcount : ∑ t ∈ P, multiplicity S t ≤ (S.card:ℝ)^2 := by
      rw [← hsum]
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => Nat.cast_nonneg _
    have hcut := sum_le_sum (s := P) (fun _ ht => (mem_filter.mp ht).2)
    rw [sum_const, nsmul_eq_mul, ← mul_sum] at hcut
    apply le_of_mul_le_mul_right _ hn
    linarith only [hcut, mul_le_mul_of_nonneg_left hcount (by positivity : 0 ≤ 2*L)]
  · have hterm (p : ℕ × ℕ) (hp : p ∈ S ×ˢ S) :
        2*L * multiplicity S (total p) ≤ (S.card:ℝ) +
          (2*L * S.card) * (if total p ∈ P then (1:ℝ) else 0) := by
      split
      · rw [mul_one]
        exact le_add_of_nonneg_of_le hn.le
          (mul_le_mul_of_nonneg_left (multiplicity_le _ _) (by positivity))
      · rename_i h
        have hlow : ¬(S.card:ℝ) ≤ 2*L*multiplicity S (total p) :=
          fun hcut => h (mem_filter.mpr ⟨mem_image_of_mem total hp,hcut⟩)
        rw [mul_zero, add_zero]
        exact (not_le.mp hlow).le
    have hpairs : (∑ p ∈ S ×ˢ S, if total p ∈ P then (1:ℝ) else 0) =
        ∑ x ∈ S, ((S.filter fun y => x+y ∈ P).card:ℝ) := by
      rw [sum_product]
      apply sum_congr rfl
      intro x _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      rfl
    have h := sum_le_sum hterm
    rw [← mul_sum, ← energy_by_sum, sum_add_distrib, sum_const, nsmul_eq_mul,
      card_product, Nat.cast_mul, ← mul_sum, hpairs] at h
    apply le_of_mul_le_mul_left _ hn
    linarith only [h,he]

end ShellAnalysis.Paper2
