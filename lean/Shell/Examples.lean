import Shell.Bridge

/-!
# Executable finite instances

These functions are intended for small examples. The proofs connect the
enumerator and the count to the predicates in the abstract reduction.
-/
namespace Shell.Examples
open Bridge

/-- Check that all nonzero residues are units. -/
def primeCheck (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun k => decide (k = 0 ∨ Nat.gcd k p = 1))

theorem primeCheck_iff (p : Nat) : primeCheck p = true ↔ Factors.IsPrime p := by
  simp only [primeCheck, Bool.and_eq_true, List.all_eq_true, decide_eq_true_iff, List.mem_range]
  constructor
  · rintro ⟨hp, h⟩
    refine ⟨hp, ?_⟩
    intro a b hd
    rcases h (a%p) (Nat.mod_lt a (by omega)) with he | he
    · exact Or.inl (Nat.dvd_iff_mod_eq_zero.mpr he)
    · have hg := (Nat.gcd_rec p a).trans he
      have h' := Nat.dvd_gcd_mul_iff_dvd_mul.mpr hd
      rw [hg, Nat.one_mul] at h'
      exact Or.inr h'
  · rintro ⟨hp, hd⟩
    refine ⟨hp, ?_⟩
    intro k hk
    by_cases hz : k = 0
    · exact Or.inl hz
    right
    obtain ⟨b, hb⟩ := Nat.gcd_dvd_right k p
    have ht : p ∣ Nat.gcd k p * b := ⟨1, by rw [Nat.mul_one]; exact hb.symm⟩
    rcases hd _ _ ht with h | ⟨t, ht⟩
    · exact False.elim (Nat.not_dvd_of_pos_of_lt (by omega) hk
        (Nat.dvd_trans h (Nat.gcd_dvd_left k p)))
    · have eq : p * (Nat.gcd k p * t) = p * 1 := by
        rw [Nat.mul_left_comm, ← ht, ← hb, Nat.mul_one]
      exact Nat.eq_one_of_mul_eq_one_right (Nat.mul_left_cancel (by omega) eq)

def primes (P : Nat) : List Nat :=
  (List.range (P+1)).filter fun p => primeCheck p && decide (P < 2*p)

theorem mem_primes {p P : Nat} :
    p ∈ primes P ↔ Factors.IsPrime p ∧ P < 2*p ∧ p ≤ P := by
  simp only [primes, List.mem_filter, List.mem_range, Bool.and_eq_true,
    primeCheck_iff, decide_eq_true_iff, Nat.lt_succ_iff]
  exact ⟨fun ⟨a,b,c⟩ => ⟨b,c,a⟩, fun ⟨b,c,a⟩ => ⟨a,b,c⟩⟩

/-- Keep one occurrence of each product, regardless of prime ordering. -/
def distinct : List Nat → List Nat
  | [] => []
  | x :: xs => let t := distinct xs; if x ∈ t then t else x :: t

theorem distinct_spec (xs : List Nat) :
    (distinct xs).Nodup ∧ ∀ k, k ∈ distinct xs ↔ k ∈ xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    rw [distinct]
    dsimp only
    split
    · rename_i hx
      refine ⟨ih.1, ?_⟩
      intro k
      rw [ih.2, List.mem_cons]
      have := (ih.2 x).mp hx
      grind
    · rename_i hx
      exact ⟨List.nodup_cons.mpr ⟨hx, ih.1⟩, by simp [ih.2]⟩

def products (P : Nat) : Nat → List Nat
  | 0 => [1]
  | r+1 => distinct ((primes P).flatMap fun p => (products P r).map (p * ·))

theorem products_nodup (P r : Nat) : (products P r).Nodup := by
  cases r with
  | zero => simp [products]
  | succ r => exact (distinct_spec _).1

theorem products_iff (P r n : Nat) : n ∈ products P r ↔ BandProduct P r n := by
  induction r generalizing n with
  | zero =>
    constructor
    · intro h
      have hn : n = 1 := by simpa [products] using h
      subst n
      exact ⟨[], rfl, rfl, by simp, by simp⟩
    · rintro ⟨xs, hx, rfl, _, _⟩
      simp [List.eq_nil_of_length_eq_zero hx, products]
  | succ r ih =>
    rw [products, (distinct_spec _).2, List.mem_flatMap]
    constructor
    · rintro ⟨p, hp, hmem⟩
      obtain ⟨hp',hband⟩ := mem_primes.mp hp
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hmem
      obtain ⟨xs, hlen, hprod, hpr, hb⟩ := (ih v).mp hv
      exact ⟨p :: xs, by simp [hlen], by rw [List.prod_cons,hprod],
        List.forall_mem_cons.mpr ⟨hp',hpr⟩, List.forall_mem_cons.mpr ⟨hband,hb⟩⟩
    · rintro ⟨xs, hlen, rfl, hpr, hb⟩
      cases xs with
      | nil => simp at hlen
      | cons p xs =>
        obtain ⟨hp,hpr'⟩ := List.forall_mem_cons.mp hpr
        obtain ⟨hpb,hb'⟩ := List.forall_mem_cons.mp hb
        refine ⟨p, mem_primes.mpr ⟨hp,hpb⟩, List.mem_map.mpr ⟨xs.prod, ?_, ?_⟩⟩
        · exact (ih _).mpr ⟨xs, by simpa using hlen, rfl, hpr', hb'⟩
        · exact (List.prod_cons).symm

def nearby (P r n D : Nat) : List Nat :=
  (products P r).filter fun m => decide (0 < m ∧ m < n ∧ n-m ≤ D)

def upper (P ℓ n D : Nat) : Nat :=
  ((commonFactors n D).map fun g =>
    Counting.progressionCount (n/g) (D/g) (products P ℓ)).sum

/-- The executable bound follows for all inputs satisfying just two
integer inequalities. The larger n need not itself be a prime product. -/
theorem verified_count {P r ℓ : Nat} (n D : Nat)
    (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r) :
    (nearby P r n D).length ≤ upper P ℓ n D := by
  apply close_count hp room (List.Nodup.sublist List.filter_sublist (products_nodup P r))
  · intro m hm
    obtain ⟨hs, hv⟩ := List.mem_filter.mp hm
    obtain ⟨a,b,c⟩ := decide_eq_true_iff.mp hv
    exact ⟨a, b, c, (products_iff P r m).mp hs⟩
  · intro d hd
    exact (products_iff P ℓ d).mpr hd

end Shell.Examples
