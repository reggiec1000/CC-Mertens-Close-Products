import Shell.Aggregate

/-!
# From progression estimates to a weighted sum of close pairs (§3.2)

This version takes the progression estimates directly in the ordered
coefficient ring. It applies to any sublist without repetitions. Only the
upper bound on individual weights and the common budget must be nonnegative.
-/

namespace Shell.WeightedPairs
open Lean.Grind Shell.Aggregate Shell.Finite Shell.Examples Shell.Multiplicity
attribute [local instance] Semiring.natCast

variable {R : Type} [CommRing R] [LE R] [LT R]
  [Std.IsLinearOrder R] [Std.LawfulOrderLT R] [OrderedRing R]

/-- One uniform bound per admissible pair of cancelled and surviving lengths. -/
def Budget (P r ℓ D : Nat) (B : R) : Prop :=
  ∀ j u : Nat, j + u = r → P^j ≤ 2^j * D → ℓ ≤ u →
    ((primes P).length : R)^j * (progressions P ℓ D u : R) ≤ B

private theorem cast_mono {a b : Nat} (h : a ≤ b) : (a : R) ≤ (b : R) := by
  have hz : (0 : R) ≤ ((b - a : Nat) : R) := OrderedRing.natCast_nonneg
  have ha := OrderedAdd.add_le_add (Std.le_refl (a : R)) hz
  rw [Semiring.add_zero, ← Semiring.natCast_add, Nat.add_sub_of_le h] at ha
  exact ha

omit [Std.LawfulOrderLT R] in
/-- Apply a scalar bound per entry without replacing it by an integer. -/
private theorem cast_sum_le {α : Type} (xs : List α) (f : α → Nat) (B : R)
    (h : ∀ x ∈ xs, (f x : R) ≤ B) :
    ((xs.map f).sum : R) ≤ (xs.length : R) * B := by
  induction xs with
  | nil =>
    rw [List.map_nil, List.sum_nil, List.length_nil, Semiring.natCast_zero,
      Semiring.zero_mul]
    exact Std.le_refl _
  | cons x xs ih =>
    obtain ⟨hx, ht⟩ := List.forall_mem_cons.mp h
    rw [List.map_cons, List.sum_cons, Semiring.natCast_add, List.length_cons,
      Semiring.natCast_succ, Semiring.right_distrib, Semiring.one_mul, Semiring.add_comm]
    exact OrderedAdd.add_le_add (ih ht) hx

/-- Sum the scalar bounds over at most 2^r masks. -/
theorem mask_le {P r ℓ D : Nat} {B : R} (hb : 0 ≤ B) (budget : Budget P r ℓ D B) :
    (maskSum P r ℓ D : R) ≤ 2^r * B := by
  have hc : (admissible P r ℓ D).length ≤ 2^r :=
    Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq (length_masks r))
  have hc' := OrderedRing.mul_le_mul_of_nonneg_right (cast_mono hc) hb
  rw [Semiring.natCast_pow, ← Semiring.ofNat_eq_natCast 2] at hc'
  apply Std.le_trans _ hc'
  unfold maskSum
  apply cast_sum_le
  intro w hw
  obtain ⟨hm, hd⟩ := List.mem_filter.mp hw
  obtain ⟨hj, hu⟩ := decide_eq_true_iff.mp hd
  rw [Semiring.natCast_mul, Semiring.natCast_pow]
  exact budget _ _ (slots hm) hj hu

/-- The full ordered-pair count, with the diagonal handled separately. -/
theorem count_le {P r ℓ D : Nat} {B : R} (hp : 1 < P)
    (room : 2^r * D * P^ℓ ≤ P^r) (hb : 0 ≤ B) (budget : Budget P r ℓ D B) :
    ((closePairs P r D).length : R) ≤
      (factorial r : R) * (((primes P).length : R)^r + 2 * 2^r * B) := by
  have hc := cast_mono (R := R) (total_sum hp room)
  rw [Semiring.natCast_mul, Semiring.natCast_add, Semiring.natCast_pow,
    Semiring.natCast_mul, CommSemiring.mul_comm] at hc
  apply Std.le_trans hc
  apply OrderedRing.mul_le_mul_of_nonneg_left _ OrderedRing.natCast_nonneg
  apply OrderedAdd.add_le_add (Std.le_refl _)
  rw [Semiring.mul_assoc, ← Semiring.ofNat_eq_natCast (α := R) 2]
  have ht : (0 : R) ≤ 2 := by
    rw [Semiring.ofNat_eq_natCast (α := R) 2]
    exact OrderedRing.natCast_nonneg
  exact OrderedRing.mul_le_mul_of_nonneg_left (mask_le hb budget) ht

/-- Any distinct close pairs can be weighted before the reduction.
The factor r! occurs once, and the symmetry factor two applies only
to unequal products. -/
theorem total_le {P r ℓ D : Nat} {W B : R} (hp : 1 < P)
    (room : 2^r * D * P^ℓ ≤ P^r)
    (pairs : List (List Nat × List Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, x ∈ closePairs P r D)
    (weight : List Nat × List Nat → R) (hw : 0 ≤ W)
    (bound : ∀ x ∈ pairs, weight x ≤ W) (hb : 0 ≤ B) (budget : Budget P r ℓ D B) :
    total pairs weight ≤ W * (factorial r : R) * (((primes P).length : R)^r + 2 * 2^r * B) := by
  have hsub : pairs ⊆ closePairs P r D := fun x hx => close x hx
  have hsize := Std.le_trans (cast_mono (nd.length_le_of_subset hsub))
    (count_le hp room hb budget)
  have hwt : total pairs weight ≤ total pairs (fun _ => W) := Finite.mono pairs bound
  rw [Coefficients.total_const, CommSemiring.mul_comm] at hwt
  rw [Semiring.mul_assoc]
  exact Std.le_trans hwt (OrderedRing.mul_le_mul_of_nonneg_left hsize hw)

/-- Equivalent entry point with the two gap inequalities made explicit. -/
theorem total_of_gaps {P r ℓ D : Nat} {W B : R} (hp : 1 < P)
    (room : 2^r * D * P^ℓ ≤ P^r)
    (pairs : List (List Nat × List Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, x.1 ∈ tuples P r ∧ x.2 ∈ tuples P r ∧
      x.1.prod - x.2.prod ≤ D ∧ x.2.prod - x.1.prod ≤ D)
    (weight : List Nat × List Nat → R) (hw : 0 ≤ W)
    (bound : ∀ x ∈ pairs, weight x ≤ W) (hb : 0 ≤ B) (budget : Budget P r ℓ D B) :
    total pairs weight ≤ W * (factorial r : R) * (((primes P).length : R)^r + 2 * 2^r * B) :=
  total_le hp room pairs nd (fun x hx => mem_closePairs.mpr (close x hx))
    weight hw bound hb budget

end Shell.WeightedPairs
