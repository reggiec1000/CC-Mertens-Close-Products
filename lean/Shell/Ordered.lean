import Shell.Examples
import Shell.Multiplicity

/-!
# Ordered smaller tuples for one fixed larger product (§3.2)

Compose the congruence count and the factorial bound. The first loss
comes from counting distinct integers by arithmetic progressions. The
second comes from allowing all orderings of the right tuple.
-/
namespace Shell.Ordered
open Shell.Examples Shell.Multiplicity

theorem blocks_le {α β : Type} (xs : List α) (f : α → List β) (B : Nat)
    (h : ∀ x, (f x).length ≤ B) :
    (xs.flatMap f).length ≤ xs.length * B := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.succ_mul, Nat.add_comm]
    exact Nat.add_le_add ih (h x)

/-- Distinct orderings with the same product are counted separately.
Repetitions of primes within a tuple are allowed. -/
theorem ordered_count {P r ℓ n D : Nat}
    (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (ts : List (List Nat)) (nd : ts.Nodup)
    (hlen : ∀ xs ∈ ts, xs.length = r)
    (prime : ∀ xs ∈ ts, ∀ p ∈ xs, Factors.IsPrime p)
    (band : ∀ xs ∈ ts, ∀ p ∈ xs, P < 2*p ∧ p ≤ P)
    (gap : ∀ xs ∈ ts, 0 < xs.prod ∧ xs.prod < n ∧ n - xs.prod ≤ D) :
    ts.length ≤ upper P ℓ n D * factorial r := by
  let block := fun m : Nat => ts.filter (fun xs => decide (xs.prod = m))
  have subset : ts ⊆ (nearby P r n D).flatMap block := by
    intro xs hx
    have hprod := (products_iff P r xs.prod).mpr
      ⟨xs, hlen xs hx, rfl, prime xs hx, band xs hx⟩
    exact List.mem_flatMap.mpr ⟨xs.prod,
      List.mem_filter.mpr ⟨hprod, decide_eq_true (gap xs hx)⟩,
      List.mem_filter.mpr ⟨hx, decide_eq_true rfl⟩⟩
  have hblock : ∀ m, (block m).length ≤ factorial r := by
    intro m
    apply Multiplicity.count_le (n := m) _ (List.Nodup.sublist List.filter_sublist nd)
    · exact fun xs hx => hlen xs (List.mem_filter.mp hx).1
    · exact fun xs hx => prime xs (List.mem_filter.mp hx).1
    · exact fun xs hx => decide_eq_true_iff.mp (List.mem_filter.mp hx).2
  exact Nat.le_trans (nd.length_le_of_subset subset)
    (Nat.le_trans (blocks_le _ block _ hblock)
      (Nat.mul_le_mul_right _ (verified_count n D hp room)))

end Shell.Ordered
