import ShellAnalysis.Paper2Projection

/-! # Paper 2 §3.2. Residues after dividing the modulus

Refine each class modulo q into at most g classes modulo q₀ = gq.
We apply Cauchy–Schwarz on the finer classes, then allow the loss g
in projecting them. This proves the needed image bound directly.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

theorem quotient_unit {c q₀ g q : ℕ} (hq₀ : 0 < q₀) (h : Nat.gcd c q₀ = g)
    (he : q = q₀/g) : ∃ u : (ZMod q)ˣ, (u : ZMod q) = ((c/g:ℕ):ZMod q) := by
  have hc := Nat.coprime_div_gcd_div_gcd (m := c) (n := q₀) (Nat.gcd_pos_of_pos_right c hq₀)
  rw [h, ← he] at hc
  exact ⟨ZMod.unitOfCoprime _ hc,rfl⟩

theorem quotient_classes {q q₀ g : ℕ} [NeZero q] (hq : q₀ = g*q) (hq₀ : 0 < q₀)
    (u : (ZMod q)ˣ) (S : Finset ℕ) :
    (S.image fun a => a % q₀).card ≤
      (S.image fun a : ℕ => (a:ZMod q) * u).card * g := by
  let f (a : ℕ) := (a:ZMod q) * u
  have hd : q ∣ q₀ := ⟨g,hq.trans (Nat.mul_comm _ _)⟩
  rw [← card_range g, ← card_product]
  apply card_le_card_of_injOn (fun k : ℕ => (f k, k/q))
  · intro k hk
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hk
    have hmod : (a%q₀:ℕ) ≡ a [MOD q] := Nat.mod_mod_of_dvd _ hd
    have hcast := (ZMod.natCast_eq_natCast_iff _ _ q).mpr hmod
    exact mem_product.mpr ⟨mem_image.mpr ⟨a,ha,by simp only [f,hcast]⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul (NeZero.pos q)).mpr
        ((Nat.mod_lt _ hq₀).trans_eq hq))⟩
  · intro a _ b _ heq
    obtain ⟨h₁,h₂⟩ := Prod.mk.inj heq
    have he : (a:ZMod q) = b := by
      simpa only [f, mul_assoc, Units.mul_inv, mul_one] using
        congrArg (fun t : ZMod q => t * (↑u⁻¹:ZMod q)) h₁
    have hmod : a % q = b % q := (ZMod.natCast_eq_natCast_iff a b q).mp he
    calc
      a = a%q + q*(a/q) := (Nat.mod_add_div _ _).symm
      _ = b := by rw [hmod,h₂,Nat.mod_add_div]

theorem quotient_images {q q₀ g : ℕ} [NeZero q] (hq : q₀ = g*q) (hq₀ : 0 < q₀)
    (u : (ZMod q)ˣ) {S B : Finset ℕ} (hs : S ⊆ B) :
    (S.card:ℝ)^2 ≤ ((S.image fun a : ℕ => (a:ZMod q) * u).card:ℝ) * g * residueCount B q₀ := by
  have h := pairs_in_fibers S (fun a => a%q₀)
  have he : residueCount S q₀ ≤ residueCount B q₀ :=
    Nat.cast_le.mpr (card_le_card (filter_subset_filter _ (product_subset_product hs hs)))
  apply h.trans
  have hc := (Nat.cast_le (α := ℝ)).mpr (quotient_classes hq hq₀ u S)
  rw [Nat.cast_mul] at hc
  exact mul_le_mul hc he (Nat.cast_nonneg _) (by positivity)

end ShellAnalysis.Paper2
