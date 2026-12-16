import ShellAnalysis.Paper2Point

/-! # Paper 2, §7. The elementary lower bound for additive energy

The signed differences belong to an interval of at most 2⌊X⌋ integers.
Every ordered pair contributes to exactly one representation count. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V07

theorem energy_lower {X : ℝ} (hx : 0 < X) (D : Finset ℕ)
    (hd : ∀ n ∈ D, 1 ≤ n ∧ (n:ℝ) ≤ X) : (D.card:ℝ)^4/(2*X) ≤ V07.energy D := by
  let S := D ×ˢ D
  let T := S.image gap
  have hsub : T ⊆ Ico (-(⌊X⌋₊:ℤ)) (⌊X⌋₊:ℤ) := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    obtain ⟨h₁,h₂⟩ := mem_product.mp hp
    obtain ⟨hl,hu⟩ := hd _ h₁
    have ha := Nat.le_floor hu
    have hb := Nat.le_floor (hd _ h₂).2
    rw [mem_Ico,gap]
    omega
  have ht : (T.card:ℝ) ≤ 2*X := by
    have h : T.card ≤ 2*⌊X⌋₊ := by
      refine (card_le_card hsub).trans_eq ?_
      rw [Int.card_Ico]
      omega
    refine (Nat.cast_le.mpr h).trans ?_
    rw [Nat.cast_mul,Nat.cast_ofNat]
    exact mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) (by norm_num)
  have htot : (∑ t ∈ T, representations D t) = (D.card:ℝ)^2 := by
    have h := sum_fiberwise_of_maps_to (s := S) (t := T) (g := gap)
      (fun _ hp => mem_image_of_mem gap hp) (fun _ => (1:ℝ))
    simpa only [representations,S,sum_const,nsmul_eq_mul,mul_one,card_product,Nat.cast_mul,sq] using h
  have hc := sum_mul_sq_le_sq_mul_sq T (fun _ => (1:ℝ)) (representations D)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,htot] at hc
  rw [div_le_iff₀ (by positivity),energy_eq_sum_sq,mul_comm _ (2*X),
    show (D.card:ℝ)^4 = ((D.card:ℝ)^2)^2 by ring]
  exact hc.trans (mul_le_mul_of_nonneg_right ht (sum_nonneg fun _ _ => sq_nonneg _))

end ShellAnalysis.Paper2
