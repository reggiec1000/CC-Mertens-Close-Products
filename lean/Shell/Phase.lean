import Shell.Moment
/-!
Multiplicative character values in real coordinates. No assumption about
the existence of a complete character family appears in these definitions.
-/
namespace Shell
open Lean.Grind

structure Phase (R : Type) [CommRing R] where
  re : Nat → R
  im : Nat → R
  re_one : re 1 = 1
  im_one : im 1 = 0
  re_mul : ∀ a b, re (a*b) = re a * re b - im a * im b
  im_mul : ∀ a b, im (a*b) = re a * im b + im a * re b

namespace Phase
variable {R : Type} [CommRing R]

def gram (χ : Phase R) (i j : Nat) : R :=
  χ.re i * χ.re j + χ.im i * χ.im j

def unitLaw (χ : Phase R) (d : Nat) : Prop :=
  ∀ n, χ.re n ^ 2 + χ.im n ^ 2 = if Nat.gcd n d = 1 then 1 else 0

end Phase
end Shell
