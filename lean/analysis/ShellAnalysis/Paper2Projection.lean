import ShellAnalysis.Paper2Modulus
import ShellAnalysis.Paper2Modular

/-!
# Paper 2, §3.2. The gcd cost of a class and of a projected ratio

A collision in the projection modulo z forces z to divide the original
difference, since division by g is exact and the normalizing unit can be
undone before reduction. The same gcd moment pays for a large common g.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

private theorem pair_cost {C : Finset ℕ} {T : Finset (ℕ × ℕ)}
    {q₀ d : ℕ} {l : ℝ} (ht : T ⊆ C ×ˢ C) (hd : ∀ p ∈ T, d ∣ gapNat p)
    (hdq : d ∣ q₀) (hq₀ : 0 < q₀) (hl : 0 < l) :
    (T.card:ℝ) * (d:ℝ)^l ≤ gcdSum C l q₀ := by
  calc
    _ = ∑ _p ∈ T, (d:ℝ)^l := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ p ∈ T, (Nat.gcd q₀ (gapNat p):ℝ)^l := by
      refine sum_le_sum fun p hp => Real.rpow_le_rpow (Nat.cast_nonneg _) ?_ hl.le
      exact Nat.cast_le.mpr (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ hq₀)
        (Nat.dvd_gcd hdq (hd p hp)))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg ht
      (fun _ _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)

theorem class_cost {C J : Finset ℕ} {q₀ g : ℕ} {l : ℝ}
    (hj : J ⊆ C) (hg : ∀ c ∈ J, g ∣ c) (hgq : g ∣ q₀)
    (hq₀ : 0 < q₀) (hl : 0 < l) :
    (J.card:ℝ)^2 * (g:ℝ)^l ≤ gcdSum C l q₀ := by
  rw [sq, ← Nat.cast_mul, ← card_product]
  refine pair_cost (product_subset_product hj hj) ?_ hgq hq₀ hl
  intro p hp
  obtain ⟨ha,hb⟩ := mem_product.mp hp
  have h := hg _ ha
  have h' := hg _ hb
  exact dvd_add (Nat.dvd_sub h h') (Nat.dvd_sub h' h)

/-- Cauchy–Schwarz for the number of equal-image pairs. -/
theorem pairs_in_fibers {α β : Type*} [DecidableEq β] (J : Finset α) (f : α → β) :
    (J.card:ℝ)^2 ≤ ((J.image f).card:ℝ) *
      (((J ×ˢ J).filter fun p => f p.1 = f p.2).card:ℝ) := by
  let r : β → ℝ := fun t => ((J.filter fun c => f c = t).card:ℝ)
  have hf (w : β → ℝ) :
      (∑ t ∈ J.image f, r t * w t) = ∑ c ∈ J, w (f c) := by
    have h := sum_fiberwise_eq_sum_filter' J (J.image f) f w
    rw [filter_eq_self.mpr (fun _ hc => mem_image_of_mem f hc)] at h
    simpa only [r, sum_const, nsmul_eq_mul] using h
  have hr : ∑ t ∈ J.image f, r t = (J.card:ℝ) := by
    simpa using hf (fun _ => 1)
  have hr₂ : (∑ t ∈ J.image f, r t ^ 2) =
      (((J ×ˢ J).filter fun p => f p.1 = f p.2).card:ℝ) := by
    simp only [sq]
    rw [hf]
    have hid (c : α) : r (f c) = ∑ a ∈ J, if f a = f c then (1:ℝ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp_rw [hid]
    rw [sum_comm, ← sum_product', ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  simpa only [one_mul, hr, one_pow, sum_const, nsmul_eq_mul, mul_one, hr₂] using
    sum_mul_sq_le_sq_mul_sq (J.image f) (fun _ => (1:ℝ)) r

theorem projection_pairs {C J : Finset ℕ} {q q₀ g : ℕ} [NeZero q] {l : ℝ}
    (hj : J ⊆ C) (hg : ∀ c ∈ J, g ∣ c) (hq : q ∣ q₀)
    (hq₀ : 0 < q₀) (hl : 0 < l) (v : (ZMod q)ˣ) (z : ℕ) (hz : z ∣ q) :
    (J.card:ℝ)^2 * (z:ℝ)^l ≤
      ((projection z (J.image fun c => ((c/g:ℕ):ZMod q) * (v:ZMod q))).card:ℝ) * gcdSum C l q₀ := by
  let u : ℕ → ZMod q := fun c => ((c/g:ℕ):ZMod q) * v
  let f : ℕ → ℕ := fun c => (u c).val % z
  let T := (J ×ˢ J).filter fun p => f p.1 = f p.2
  have hlift (c : ℕ) (hc : c ∈ J) :
      (u c).val * (↑v⁻¹:ZMod q).val * g ≡ c [MOD q] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_mul,
      ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
    unfold u
    rw [mul_assoc _ (↑v:ZMod q), Units.mul_inv, mul_one, ← Nat.cast_mul,
      Nat.div_mul_cancel (hg c hc)]
  have hdiv (p : ℕ × ℕ) (hp : p ∈ T) : z ∣ gapNat p := by
    obtain ⟨hp,he⟩ := mem_filter.mp hp
    obtain ⟨ha,hb⟩ := mem_product.mp hp
    have h : (u p.1).val ≡ (u p.2).val [MOD z] := he
    have h' := ((hlift _ ha).of_dvd hz).symm.trans
      (((h.mul_right (↑v⁻¹:ZMod q).val).mul_right g).trans ((hlift _ hb).of_dvd hz))
    exact dvd_add h'.symm.dvd' h'.dvd'
  have ht : T ⊆ C ×ˢ C := (filter_subset _ _).trans (product_subset_product hj hj)
  have hcost := pair_cost ht hdiv (hz.trans hq) hq₀ hl
  have him : projection z (J.image u) = J.image f := by rw [projection, image_image]; rfl
  rw [him]
  refine (mul_le_mul_of_nonneg_right (pairs_in_fibers J f) (by positivity : 0 ≤ (z:ℝ)^l)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg _)

end ShellAnalysis.Paper2
