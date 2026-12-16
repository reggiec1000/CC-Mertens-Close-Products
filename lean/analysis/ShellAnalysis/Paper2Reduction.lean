import ShellAnalysis.Paper2Modular

/-! # Paper 2, §3.3. Projections to divisor moduli

Reducing canonical representatives modulo a divisor gives the same
cardinality as taking the image under the quotient ring map.
-/
namespace ShellAnalysis.Paper2
open Finset

theorem projection_card {q z : ℕ} [NeZero q] (hz : z ∣ q) (T : Finset (ZMod q)) :
    (projection z T).card = (T.image (ZMod.castHom hz (ZMod z))).card := by
  let : NeZero z := ⟨ne_zero_of_dvd_ne_zero (NeZero.ne q) hz⟩
  have h : projection z T = (T.image (ZMod.castHom hz (ZMod z))).image ZMod.val := by
    simp only [projection, image_image, Function.comp_def, ZMod.castHom_apply,
      ← ZMod.natCast_val, ZMod.val_natCast]
  rw [h, card_image_of_injective _ (ZMod.val_injective z)]

end ShellAnalysis.Paper2
