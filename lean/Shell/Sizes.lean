import Shell.CloseMoment

/-!
# Two finite size tests for the fixed-modulus proof (§§3.2 and 3.4)

One test gives both the room for a divisor and the number of powers left
after cancellation, for every admissible mask. The other gives the short
moment cutoff for every modulus. The strict lower edge of the band gains
one unit when the real endpoint is replaced by an integer.
-/

namespace Shell.Sizes
open Lean.Grind Shell.Finite Shell.Examples Shell.CloseMoment Shell.FixedModulus
attribute [local instance] Semiring.natCast

variable {P L r ℓ v D j u : Nat}

/-- Integer conditions independent of the particular modulus and cancellation. -/
structure Tests (P L r ℓ v D : Nat) : Prop where
  reserve : 2^r * D * P^(max ℓ (2*v)) ≤ P^r
  short : 2^ℓ * L^v ≤ (P+1)^ℓ

theorem Tests.room (s : Tests P L r ℓ v D) (hp : 1 < P) :
    2^r * D * P^ℓ ≤ P^r :=
  Nat.le_trans (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right (Nat.lt_trans Nat.zero_lt_one hp) (Nat.le_max_left _ _)))
    s.reserve

/-- The same reserve covers every cancellation count allowed by g ≤ D. -/
theorem Tests.survive (s : Tests P L r ℓ v D) (hp : 1 < P)
    (hlen : j + u = r) (hg : P^j ≤ 2^j * D) :
    ℓ ≤ u ∧ 2*v ≤ u := by
  have hj : j ≤ r := hlen ▸ Nat.le_add_right j u
  have hgj := Nat.le_trans hg
    (Nat.mul_le_mul_right D (Nat.pow_le_pow_right (by decide : 0 < 2) hj))
  have hpow : P^(j + max ℓ (2*v)) ≤ P^(j + u) := by
    rw [hlen, Nat.pow_add]
    exact Nat.le_trans (Nat.mul_le_mul_right _ hgj) s.reserve
  exact Nat.max_le.mp (Nat.le_of_add_le_add_left ((Nat.pow_le_pow_iff_right hp).mp hpow))

/-- The band condition on an integer p gives P+1 ≤ 2p. This works for
the empty product too, including a modulus equal to one. -/
theorem lower_edge (xs : List Nat) (hb : ∀ p ∈ xs, P < 2*p) :
    (P+1)^xs.length ≤ 2^xs.length * xs.prod := by
  induction xs with
  | nil => exact Nat.le_refl 1
  | cons p xs ih =>
    obtain ⟨hp, ht⟩ := List.forall_mem_cons.mp hb
    rw [List.prod_cons, List.length_cons, Nat.pow_succ', Nat.pow_succ',
      Nat.mul_mul_mul_comm 2]
    exact Nat.mul_le_mul (Nat.succ_le_of_lt hp) (ih ht)

theorem Tests.cut (s : Tests P L r ℓ v D) :
    ∀ d ∈ products P ℓ, L^v ≤ d := by
  intro d hd
  obtain ⟨xs, hl, hprod, _, hb⟩ := (products_iff P ℓ d).mp hd
  have h := lower_edge (P := P) xs (fun p hp => (hb p hp).1)
  rw [hl, hprod] at h
  exact Nat.le_of_mul_le_mul_left (Nat.le_trans s.short h) (Nat.pow_pos (by decide))

section Rounding
variable {R : Type} [CommRing R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

private theorem cast_mono {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have hz : (0 : R) ≤ ((b - a : Nat) : R) := OrderedRing.natCast_nonneg
  have ha := OrderedAdd.add_le_add (Std.le_refl (a : R)) hz
  rw [Semiring.add_zero, ← Semiring.natCast_add, Nat.add_sub_of_le h] at ha
  exact ha

private theorem reflect_le {a b : Nat} (h : (a : R) ≤ (b : R)) : a ≤ b := by
  apply Nat.le_of_not_gt
  intro hlt
  have hs := cast_mono (R := R) (show b+1 ≤ a from hlt)
  rw [Semiring.natCast_succ] at hs
  have : (0 : R) < 1 := OrderedRing.zero_lt_one
  grind

/-- Floor rounding preserves the half-open band exactly. -/
theorem band_iff {x : R} (lo : (P : R) ≤ x) (hi : x < (P : R) + 1) (p : Nat) :
    (P < 2*p ∧ p ≤ P) ↔ (x < 2 * (p : R) ∧ (p : R) ≤ x) := by
  have htwo : (((2*p : Nat)) : R) = 2 * (p : R) := by
    rw [Semiring.natCast_mul, ← Semiring.ofNat_eq_natCast (α := R) 2]
  rw [← htwo]
  constructor
  · rintro ⟨hp, hp'⟩
    have h := cast_mono (R := R) (Nat.succ_le_of_lt hp)
    rw [Semiring.natCast_succ] at h
    exact ⟨Std.lt_of_lt_of_le hi h, Std.le_trans (cast_mono hp') lo⟩
  · rintro ⟨hp, hp'⟩
    constructor
    · apply Nat.lt_of_not_ge
      intro h
      exact (Std.not_lt.mpr (Std.le_trans (cast_mono h) lo)) hp
    · apply Nat.le_of_not_gt
      intro h
      have h' := cast_mono (R := R) (Nat.succ_le_of_lt h)
      rw [Semiring.natCast_succ] at h'
      exact (Std.not_lt.mpr (Std.le_trans h' hp')) hi

/-- For a real band endpoint x, take P = floor x and L = floor (2x).
Only the upper inequality for L is needed. The short test uses the exact
power v. The reserve has a spare factor 2^r for rounding down P. -/
theorem of_endpoints {x : R} (hp : 1 < P) (lo : (P : R) ≤ x)
    (hi : x < (P : R) + 1) (hL : (L : R) ≤ 2*x)
    (large : 4^r * (D : R) * x^(max ℓ (2*v)) ≤ x^r)
    (short : 2^ℓ * (2*x)^v ≤ x^ℓ) :
    Tests P L r ℓ v D := by
  have htwo : (0 : R) ≤ 2 := by
    rw [Semiring.ofNat_eq_natCast (α := R) 2]
    exact OrderedRing.natCast_nonneg
  have hxl : (0 : R) ≤ x := Std.le_trans OrderedRing.natCast_nonneg lo
  have hp1 := cast_mono (R := R) (Nat.le_of_lt hp)
  rw [Semiring.natCast_one] at hp1
  have hx : x ≤ 2 * (P : R) := by grind
  constructor
  · have hz : (0 : R) ≤ 4^r * (D : R) :=
      OrderedRing.mul_nonneg (pow_nonneg (by grind) _) OrderedRing.natCast_nonneg
    have hr := Std.le_trans
      (OrderedRing.mul_le_mul_of_nonneg_left
        (pow_mono OrderedRing.natCast_nonneg lo (max ℓ (2*v))) hz)
      (Std.le_trans large (pow_mono hxl hx r))
    have hfour : (4 : R)^r = 2^r * 2^r := by
      rw [← CommSemiring.mul_pow, show (2 : R) * 2 = 4 by grind]
    rw [hfour, CommSemiring.mul_pow] at hr
    have hmul : 2^r * (2^r * (D : R) * (P : R)^(max ℓ (2*v))) ≤ 2^r * (P : R)^r := by
      simp only [Semiring.mul_assoc] at hr ⊢
      exact hr
    apply Nat.le_of_mul_le_mul_left (c := 2^r) _ (Nat.pow_pos (by decide))
    apply reflect_le (R := R)
    simp only [Semiring.natCast_mul, Semiring.natCast_pow,
      ← Semiring.ofNat_eq_natCast (α := R) 2]
    exact hmul
  · have hpow := Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
      (pow_mono OrderedRing.natCast_nonneg hL v) (pow_nonneg htwo ℓ))
      (Std.le_trans short (pow_mono hxl (Std.le_of_lt hi) ℓ))
    apply reflect_le (R := R)
    rw [Semiring.natCast_mul, Semiring.natCast_pow, Semiring.natCast_pow,
      Semiring.natCast_pow, Semiring.natCast_succ P, ← Semiring.ofNat_eq_natCast (α := R) 2]
    exact hpow

end Rounding

section Weighted
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]
variable {S : Smooth R P L} {X M ρ U E K W B : R} {idx : Nat → Type}

/-- The close-moment estimate with only the two size tests. All admissible
cancelled lengths automatically leave enough surviving factors. -/
theorem weighted (a : Estimates S ℓ v X M ρ U E K)
    (F : ∀ d ∈ products P ℓ, Data (idx d) S d X M ρ)
    (hp : 1 < P) (sizes : Tests P L r ℓ v D) (hb : 0 ≤ B)
    (scalar : ∀ j u : Nat, j+u = r → P^j ≤ 2^j*D →
      ((primes P).length : R)^j * (D * envelope X M ρ U E K u v) ≤ B)
    (pairs : List (List Nat × List Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, x ∈ Aggregate.closePairs P r D)
    (weight : List Nat × List Nat → R)
    (hw : 0 ≤ W) (bound : ∀ x ∈ pairs, weight x ≤ W) :
    total pairs weight ≤ W * (Multiplicity.factorial r : R) *
      (((primes P).length : R)^r + 2 * 2^r * B) :=
  CloseMoment.weighted a F hp (sizes.room hp) sizes.cut hb
    (fun j u hlen hg _ => ⟨(sizes.survive hp hlen hg).2, scalar j u hlen hg⟩)
    pairs nd close weight hw bound

end Weighted

end Shell.Sizes
