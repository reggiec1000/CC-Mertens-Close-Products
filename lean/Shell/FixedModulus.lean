import Shell.Progression
import Shell.Orthogonality
import Shell.WeightedPairs

/-!
# The finite inequality behind (3.4) and (3.5)

Work before division by A^u. The smoothing weights are at least one on
the band. X bounds the exceptional absolute sums (typically just the
principal character), M bounds the other sums and ρ bounds the exceptional
character mass at each modulus. There is no GRH axiom here.
-/
namespace Shell.FixedModulus
open Lean.Grind Shell.Finite Shell.Coefficients Shell.Power Shell.Progression
attribute [local instance] Semiring.natCast
variable {R ι : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- The size parameter L is a cutoff for primes in the smooth sum. -/
structure Smooth (R : Type) [CommRing R] [LE R] (P L : Nat) where
  ps : List Nat
  w : Nat → R
  nodup : ps.Nodup
  prime : ∀ p ∈ ps, Factors.IsPrime p
  support : ∀ p ∈ ps, 0 < p ∧ p ≤ L
  cover : Examples.primes P ⊆ ps
  pos : ∀ p ∈ ps, 0 ≤ w p
  onBand : ∀ p ∈ Examples.primes P, 1 ≤ w p

variable {P L : Nat}

/-- A full weighted character family and an upper bound on each of
its two parts. The index type may depend on the modulus. -/
structure Data (ι : Type) (S : Smooth R P L) (d : Nat) (X M ρ : R) where
  chars : List ι
  μ : ι → R
  z : ι → Phase R
  x : ι → R
  keep : ι → Bool
  family : Orthogonality.Family d chars μ z
  weight_pos : ∀ χ ∈ chars, 0 ≤ μ χ
  abs_pos : ∀ χ ∈ chars, 0 ≤ x χ
  norm : ∀ χ ∈ chars, x χ ^ 2 = lin S.ps S.w (z χ).re ^ 2 + lin S.ps S.w (z χ).im ^ 2
  bound : ∀ χ ∈ chars, keep χ = true → x χ ≤ M
  exception : ∀ χ ∈ chars, keep χ = false → x χ ≤ X
  mass : total chars (fun χ => if keep χ then 0 else μ χ) ≤ ρ

variable {S : Smooth R P L} {X M ρ : R} {u v d : Nat}

/-- Diagonal cost of the short moment in the unscaled variables. -/
def cost (S : Smooth R P L) (v : Nat) : R :=
  (Multiplicity.factorial v : R) * (total S.ps (fun p => S.w p ^ 2)) ^ v

/-- The nonprincipal part of (3.4), followed by extraction. -/
theorem selected (F : Data ι S d X M ρ) (hu : 2*v ≤ u) (hd : L^v ≤ d)
    (hm : 0 ≤ M) :
    total F.chars (fun χ => if F.keep χ then F.μ χ * F.x χ ^ u else 0) ≤
      M ^ (u-2*v) * cost S v := by
  let ns := support S.ps v
  have nd : ns.Nodup := support_nodup S.ps v
  have cov : ∀ xs ∈ tuples S.ps v, xs.prod ∈ ns :=
    fun xs hx => support_iff.mpr ⟨xs, hx, rfl⟩
  have est := Moment.fixed_modulus hu ns nd (support_range S.support hd)
    (coeff S.ps v S.w) F.chars F.keep F.μ F.x (fun χ => (F.z χ).gram) M
    hm F.weight_pos F.abs_pos F.bound
    (fun χ h => expand S.ps ns v S.w (F.z χ) (F.x χ) nd cov (F.norm χ h))
    (fun i _ j _ => F.family.orth i j)
  exact Std.le_trans est (OrderedRing.mul_le_mul_of_nonneg_left
    (norm_le S.ps ns v S.w S.nodup S.prime nd) (pow_nonneg hm _))

theorem exceptional (F : Data ι S d X M ρ) (u : Nat) (hX : 0 ≤ X) :
    total F.chars (fun χ => if F.keep χ then 0 else F.μ χ * F.x χ ^ u) ≤ X ^ u * ρ := by
  apply Std.le_trans _ (OrderedRing.mul_le_mul_of_nonneg_left F.mass (pow_nonneg hX u))
  rw [← scale]
  apply Finite.mono
  intro χ hχ
  cases h : F.keep χ with
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    rw [CommSemiring.mul_comm (X^u)]
    exact OrderedRing.mul_le_mul_of_nonneg_left
      (pow_mono (F.abs_pos χ hχ) (F.exception χ hχ h) u) (F.weight_pos χ hχ)
  | true => simp [Semiring.mul_zero, Std.le_refl]

theorem one_class (F : Data ι S d X M ρ) (hu : 2*v ≤ u) (hd : L^v ≤ d)
    (hm : 0 ≤ M) (hX : 0 ≤ X) (h : Nat) :
    ((Aggregate.reduced P u d h).length : R) ≤ X^u * ρ + M^(u-2*v) * cost S v := by
  apply Std.le_trans (residue_le S.ps S.w S.cover S.pos S.onBand
    F.chars F.μ F.x F.z F.weight_pos F.abs_pos F.norm F.family.units F.family.orth)
  have est := OrderedAdd.add_le_add (exceptional F u hX) (selected F hu hd hm)
  rw [← total_add] at est
  apply Std.le_trans _ est
  apply Std.le_of_eq
  apply Finite.congr
  intro χ _
  cases hc : F.keep χ <;> simp [AddCommMonoid.add_zero, AddCommMonoid.zero_add]

/-- Summing over the actual distinct moduli and all positive shifts.
No principal bound is imposed on the selected characters or vice versa. -/
theorem progression_bound {ℓ D : Nat} {idx : Nat → Type}
    (F : ∀ d ∈ Examples.products P ℓ, Data (idx d) S d X M ρ)
    (hu : 2*v ≤ u) (small : ∀ d ∈ Examples.products P ℓ, L^v ≤ d)
    (hm : 0 ≤ M) (hX : 0 ≤ X) :
    (Aggregate.progressions P ℓ D u : R) ≤
      D * ((Examples.products P ℓ).length * (X^u * ρ + M^(u-2*v) * cost S v)) := by
  unfold Aggregate.progressions
  rw [cast_total]
  let B := X^u * ρ + M^(u-2*v) * cost S v
  have eq := total_const (List.range' 1 D) ((Examples.products P ℓ).length * B)
  rw [List.length_range'] at eq
  rw [← eq]
  apply Finite.mono
  intro h _
  rw [cast_total, ← total_const]
  apply Finite.mono
  intro d hd
  exact one_class (F d hd) hu (small d hd) hm hX h

/-- The cancellation in (3.5) in multiplicative form. K * U bounds the
modulus count while U * cost ≤ E encodes the saving at the same scale U.
In the paper U = Q^(1-k). No division or logarithms are required. -/
theorem cancel {N K U E : R} (C A B : R) (hK : 0 ≤ K) (hC : 0 ≤ C)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (card : N ≤ K * U) (save : U * C ≤ E) :
    N * (A + B * C) ≤ K * U * A + K * E * B := by
  have hn := OrderedAdd.add_le_add hA (OrderedRing.mul_nonneg hB hC)
  rw [AddCommMonoid.zero_add] at hn
  apply Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_right card hn)
  rw [Semiring.left_distrib]
  apply OrderedAdd.add_le_add (Std.le_refl _)
  have hh := OrderedRing.mul_le_mul_of_nonneg_right
    (OrderedRing.mul_le_mul_of_nonneg_left save hK) hB
  exact Std.le_trans (Std.le_of_eq (by grind)) hh

end Shell.FixedModulus
