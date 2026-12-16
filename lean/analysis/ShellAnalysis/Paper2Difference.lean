import ShellAnalysis.Paper2Data
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Paper 2, §3.1. From small differences to small doubling

Take differences in the integers so negative values are counted too.
The difference form of Plünnecke–Ruzsa then controls the natural sumset.
-/
namespace ShellAnalysis.Paper2
open Finset
open scoped Pointwise

theorem double_of_diff {A : Finset ℕ} {T : ℝ} (hA : A.Nonempty)
    (h : (((A ×ˢ A).image (fun p => (p.1:ℤ) - p.2)).card:ℝ) ≤ (A.card:ℝ) * T) :
    ((A+A).card:ℝ) ≤ (A.card:ℝ)*T^2 := by
  let f := Nat.castRingHom ℤ
  have hi : Function.Injective f := Nat.cast_injective
  have hdiff : A.image f - A.image f = (A ×ˢ A).image (fun p => (p.1:ℤ) - p.2) := by
    ext z
    constructor
    · intro hz
      obtain ⟨x,hx,y,hy,rfl⟩ := mem_sub.mp hz
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
      obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
      exact mem_image.mpr ⟨(a,b),mem_product.mpr ⟨ha,hb⟩,rfl⟩
    · intro hz
      obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_image.mp hz
      obtain ⟨ha,hb⟩ := mem_product.mp hab
      exact mem_sub.mpr ⟨f a,mem_image_of_mem f ha,f b,mem_image_of_mem f hb,rfl⟩
  have hp := pluennecke_ruzsa_inequality_nsmul_sub (hA.image f) (A.image f) 2
  rw [two_nsmul, ← Finset.image_add f, hdiff,
    card_image_of_injective _ hi, card_image_of_injective _ hi] at hp
  have hp' := (NNRat.cast_le (K := ℝ)).mpr hp
  push_cast at hp'
  have hpos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hr := (div_le_iff₀ hpos).mpr (h.trans_eq (mul_comm _ _))
  rw [mul_comm (A.card:ℝ)]
  exact hp'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 2) hpos.le)

end ShellAnalysis.Paper2
