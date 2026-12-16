import Shell.Factors

/-!
# Multiplicity of an ordered prime product

Insert each prime in all available positions. The resulting list has r!
entries, possibly including repeats. It covers every ordered prime tuple
of that length with the same product.
-/

namespace Shell.Multiplicity

open Shell.Factors

/-- The factorial, starting at 0! = 1. -/
def factorial : Nat → Nat
  | 0 => 1
  | r + 1 => (r + 1) * factorial r

/-- Two primes related by divisibility must be equal. -/
theorem eq_of_dvd {p q : Nat} (hp : IsPrime p) (hq : IsPrime q) (hd : p ∣ q) :
    p = q := by
  apply Nat.dvd_antisymm hd
  obtain ⟨k, heq⟩ := hd
  rcases hq.2 p k ⟨1, by rw [Nat.mul_one, heq]⟩ with h | h
  · exact h
  · have hpos : 0 < p * k := heq ▸ Nat.lt_trans Nat.zero_lt_one hq.1
    have hkp := Nat.pos_of_mul_pos_left hpos
    have hlt := Nat.mul_lt_mul_of_pos_right hp.1 hkp
    rw [Nat.one_mul, ← heq] at hlt
    exact False.elim (Nat.not_le_of_lt hlt (Nat.le_of_dvd hkp h))

/-- A prime dividing a tuple product occurs in the tuple. -/
theorem mem_of_dvd {p : Nat} (hp : IsPrime p) (xs : List Nat)
    (hx : ∀ q ∈ xs, IsPrime q) (hd : p ∣ xs.prod) : p ∈ xs := by
  induction xs with
  | nil => exact False.elim (Nat.ne_of_gt hp.1 (Nat.dvd_one.mp hd))
  | cons q xs ih =>
    obtain ⟨hq, hxs⟩ := List.forall_mem_cons.mp hx
    rw [List.prod_cons] at hd
    rcases hp.2 q xs.prod hd with h | h
    · exact List.mem_cons.mpr (Or.inl (eq_of_dvd hp hq h))
    · exact List.mem_cons_of_mem q (ih hxs h)

/-- The positions are distinguished even when some primes coincide. -/
def orders : List Nat → List (List Nat)
  | [] => [[]]
  | p :: xs => (List.range (xs.length + 1)).flatMap fun i =>
      (orders xs).map fun ys => ys.take i ++ p :: ys.drop i

theorem orders_length (xs : List Nat) : (orders xs).length = factorial xs.length := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    rw [orders, List.length_flatMap, List.length_cons, factorial]
    simp only [List.length_map, ih]
    change ((List.range (xs.length + 1)).map
      (Function.const Nat (factorial xs.length))).sum = _
    rw [List.map_const, List.sum_replicate_nat, List.length_range]

/-- Remove one occurrence of the first prime, then reinsert it in its old slot. -/
theorem mem_orders (xs ys : List Nat)
    (hx : ∀ p ∈ xs, IsPrime p) (hy : ∀ p ∈ ys, IsPrime p)
    (hlen : ys.length = xs.length) (heq : ys.prod = xs.prod) :
    ys ∈ orders xs := by
  induction xs generalizing ys with
  | nil => exact List.mem_singleton.mpr (List.length_eq_zero_iff.mp hlen)
  | cons p xs ih =>
    obtain ⟨hp, hxs⟩ := List.forall_mem_cons.mp hx
    rw [List.prod_cons] at heq
    have hm := mem_of_dvd hp ys hy ⟨xs.prod, heq⟩
    obtain ⟨us, vs, rfl⟩ := List.append_of_mem hm
    rw [List.length_append, List.length_cons, List.length_cons, Nat.add_succ] at hlen
    have hlen' := Nat.succ.inj hlen
    have hslot : us.length < xs.length + 1 :=
      Nat.lt_succ_of_le (hlen' ▸ Nat.le_add_right us.length vs.length)
    rw [List.prod_append, List.prod_cons, Nat.mul_left_comm us.prod p] at heq
    have htail : us ++ vs ∈ orders xs := by
      apply ih _ hxs
      · intro q hq
        apply hy q
        rcases List.mem_append.mp hq with h | h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ (List.mem_cons_of_mem p h)
      · exact List.length_append.trans hlen'
      · exact List.prod_append.trans
          (Nat.mul_left_cancel (Nat.lt_trans Nat.zero_lt_one hp.1) heq)
    rw [orders]
    refine List.mem_flatMap.mpr ⟨us.length, List.mem_range.mpr hslot, ?_⟩
    exact List.mem_map.mpr ⟨us ++ vs, htail, by rw [List.take_left, List.drop_left]⟩

/-- At most r! distinct ordered r-tuples of primes give a fixed product n.
The tuples must be distinct from one another. Their entries need not be. -/
theorem count_le {r n : Nat} (ts : List (List Nat)) (nd : ts.Nodup)
    (hlen : ∀ xs ∈ ts, xs.length = r)
    (hp : ∀ xs ∈ ts, ∀ p ∈ xs, IsPrime p)
    (hprod : ∀ xs ∈ ts, xs.prod = n) :
    ts.length ≤ factorial r := by
  cases ts with
  | nil => exact Nat.zero_le _
  | cons xs ts =>
    have hx : xs ∈ xs :: ts := List.mem_cons_self
    have hsub : xs :: ts ⊆ orders xs := by
      intro ys hy
      exact mem_orders xs ys (hp xs hx) (hp ys hy)
        ((hlen ys hy).trans (hlen xs hx).symm)
        ((hprod ys hy).trans (hprod xs hx).symm)
    have bound := nd.length_le_of_subset hsub
    rw [orders_length, hlen xs hx] at bound
    exact bound

end Shell.Multiplicity
