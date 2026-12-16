import ShellAnalysis.Paper2Data
import Mathlib.Combinatorics.Additive.PluenneckeRuzsa

/-! # Paper 2, §3.1. A triple sumset from a doubling bound

Embed the natural numbers in the integers to apply Plünnecke–Ruzsa
in an abelian group. The bound for the triple sumset uses the third
power of the doubling factor.
-/
namespace ShellAnalysis.Paper2
open Finset
open scoped Pointwise

theorem triple_le {A : Finset ℕ} {T : ℝ} (hA : A.Nonempty)
    (h : ((A + A).card:ℝ) ≤ (A.card:ℝ) * T) :
    (((A + A) + A).card:ℝ) ≤ (A.card:ℝ) * T^3 := by
  let f := Nat.castRingHom ℤ
  have hi : Function.Injective f := Nat.cast_injective
  have hp := pluennecke_ruzsa_inequality_nsmul_add (hA.image f) (A.image f) 3
  rw [show 3 = (2+1:ℕ) from rfl, add_nsmul, one_nsmul, two_nsmul,
    ← Finset.image_add f, ← Finset.image_add f] at hp
  simp only [card_image_of_injective _ hi] at hp
  have hp' := (NNRat.cast_le (K := ℝ)).mpr hp
  push_cast at hp'
  have hpos : 0 < (A.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr hA)
  have hr := (div_le_iff₀ hpos).mpr (h.trans_eq (mul_comm _ _))
  rw [mul_comm (A.card:ℝ)]
  exact hp'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hr 3) hpos.le)

end ShellAnalysis.Paper2
