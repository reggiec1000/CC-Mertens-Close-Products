import Shell.Divisors

/-!
# Divisors of a product of primes in a fixed band

Given a factorisation of the product into two integers, assign each
occurrence in the list to one side using Euclid's lemma. This works
with repeated primes, with the empty product, and with either side a unit.
-/

namespace Shell.Factors

/-- Primality in the form used by the splitting argument. -/
def IsPrime (p : Nat) : Prop :=
  1 < p ∧ ∀ n m : Nat, p ∣ n * m → p ∣ n ∨ p ∣ m

/-- Both factors admit band-prime lists whose lengths add to the original length. -/
theorem split {P b c : Nat} (xs : List Nat)
    (hprime : ∀ p ∈ xs, IsPrime p) (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P)
    (heq : xs.prod = b * c) :
    ∃ ys zs : List Nat, ys.prod = b ∧ zs.prod = c ∧ ys.length + zs.length = xs.length ∧
      (∀ p ∈ ys, IsPrime p ∧ P < 2 * p ∧ p ≤ P) ∧
      (∀ p ∈ zs, IsPrime p ∧ P < 2 * p ∧ p ≤ P) := by
  induction xs generalizing b c with
  | nil =>
    exact ⟨[], [], (Nat.eq_one_of_mul_eq_one_right heq.symm).symm,
      (Nat.eq_one_of_mul_eq_one_left heq.symm).symm, rfl,
      (fun _ h => nomatch h), (fun _ h => nomatch h)⟩
  | cons p xs ih =>
    obtain ⟨hp, hps⟩ := List.forall_mem_cons.mp hprime
    obtain ⟨hbp, hbps⟩ := List.forall_mem_cons.mp hband
    have hpos := Nat.lt_trans Nat.zero_lt_one hp.1
    rw [List.prod_cons] at heq
    have hd : p ∣ b * c := ⟨xs.prod, heq.symm⟩
    rcases hp.2 b c hd with ⟨b', rfl⟩ | ⟨c', rfl⟩
    · rw [Nat.mul_assoc] at heq
      obtain ⟨ys, zs, hy, hz, hlen, hys, hzs⟩ :=
        ih hps hbps (Nat.mul_left_cancel hpos heq)
      exact ⟨p :: ys, zs, by rw [List.prod_cons, hy], hz,
        by rw [List.length_cons, Nat.succ_add, hlen, List.length_cons],
        List.forall_mem_cons.mpr ⟨⟨hp, hbp⟩, hys⟩, hzs⟩
    · rw [Nat.mul_left_comm b p] at heq
      obtain ⟨ys, zs, hy, hz, hlen, hys, hzs⟩ :=
        ih hps hbps (Nat.mul_left_cancel hpos heq)
      exact ⟨ys, p :: zs, hy, by rw [List.prod_cons, hz],
        by rw [List.length_cons, Nat.add_succ, hlen, List.length_cons],
        hys, List.forall_mem_cons.mpr ⟨⟨hp, hbp⟩, hzs⟩⟩

/-- In particular, every divisor is a product of primes in the same band. -/
theorem ofDvd {P b : Nat} (xs : List Nat)
    (hprime : ∀ p ∈ xs, IsPrime p) (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P)
    (hd : b ∣ xs.prod) :
    ∃ ys : List Nat, ys.prod = b ∧ (∀ p ∈ ys, IsPrime p) ∧
      (∀ p ∈ ys, P < 2 * p ∧ p ≤ P) := by
  obtain ⟨c, heq⟩ := hd
  obtain ⟨ys, _, hy, _, _, hys, _⟩ := split xs hprime hband heq
  exact ⟨ys, hy, fun p hp => (hys p hp).1, fun p hp => (hys p hp).2⟩

/-- A product at least P^ℓ must have at least ℓ factors. -/
theorem lengthLower {P ℓ : Nat} (xs : List Nat) (hP : 1 < P)
    (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P) (hlo : P ^ ℓ ≤ xs.prod) :
    ℓ ≤ xs.length := by
  apply Nat.le_of_not_gt
  intro h
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt hP h)
    (Nat.le_trans hlo (Divisors.prodBounds xs hband).1)

end Shell.Factors
