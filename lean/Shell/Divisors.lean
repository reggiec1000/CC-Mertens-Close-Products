import Std

/-!
# Selecting a divisor from the second product

For the congruence count in §3.2, the list records individual factors,
including repeats. The strict lower band edge is written as `P < 2 * p`
to avoid division. The argument preserves any predicate on the factors,
so the caller may supply its own definition of primality.
-/

namespace Shell.Divisors

/-- The two size bounds for a product of factors in the band. -/
theorem prodBounds {P : Nat} (xs : List Nat)
    (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P) :
    xs.prod ≤ P ^ xs.length ∧ P ^ xs.length ≤ 2 ^ xs.length * xs.prod := by
  induction xs with
  | nil => exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | cons p xs ih =>
    obtain ⟨hpLo, hpHi⟩ := hband p List.mem_cons_self
    obtain ⟨hi, lo⟩ := ih (fun q hq => hband q (List.mem_cons_of_mem p hq))
    rw [List.prod_cons, List.length_cons, Nat.pow_succ, Nat.pow_succ]
    constructor
    · rw [Nat.mul_comm p]
      exact Nat.mul_le_mul hi hpHi
    · calc
        P ^ xs.length * P ≤ (2 ^ xs.length * xs.prod) * (2 * p) :=
          Nat.mul_le_mul lo (Nat.le_of_lt hpLo)
        _ = 2 ^ xs.length * 2 * (p * xs.prod) := by
          rw [Nat.mul_mul_mul_comm, Nat.mul_comm xs.prod p]

/-- Taking the first ℓ factors gives an explicit divisor, including for ℓ = 0. -/
theorem selectPrefix {P ℓ Q : Nat} (xs : List Nat) (hlen : ℓ ≤ xs.length)
    (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P) (hQ : Q ≤ P ^ (ℓ + 1)) :
    (xs.take ℓ).prod ∣ xs.prod ∧ (xs.take ℓ).prod ≤ P ^ ℓ ∧
    P ^ ℓ ≤ 2 ^ ℓ * (xs.take ℓ).prod ∧ Q ≤ 2 ^ ℓ * (xs.take ℓ).prod * P := by
  have hb := prodBounds (P := P) (xs.take ℓ)
    (fun p hp => hband p (List.mem_of_mem_take hp))
  rw [List.length_take, Nat.min_eq_left hlen] at hb
  refine ⟨?_, hb.1, hb.2, ?_⟩
  · exact ⟨(xs.drop ℓ).prod, by rw [← List.prod_append, List.take_append_drop]⟩
  · rw [Nat.pow_succ] at hQ
    exact Nat.le_trans hQ (Nat.mul_le_mul_right P hb.2)

/-- Numerical form for use with the close-pair congruence lemma. -/
theorem select {P ℓ Q : Nat} (xs : List Nat) (hlen : ℓ ≤ xs.length)
    (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P) (hQ : Q ≤ P ^ (ℓ + 1)) :
    ∃ d : Nat, d ∣ xs.prod ∧ d ≤ P ^ ℓ ∧ P ^ ℓ ≤ 2 ^ ℓ * d ∧
      Q ≤ 2 ^ ℓ * d * P :=
  ⟨(xs.take ℓ).prod, selectPrefix xs hlen hband hQ⟩

/-- The selected divisor has a witness in the prescribed family of moduli. -/
theorem selectFactors {P ℓ Q : Nat} {Prime : Nat → Prop} (xs : List Nat)
    (hlen : ℓ ≤ xs.length) (hprime : ∀ p ∈ xs, Prime p)
    (hband : ∀ p ∈ xs, P < 2 * p ∧ p ≤ P) (hQ : Q ≤ P ^ (ℓ + 1)) :
    ∃ ys zs : List Nat, xs = ys ++ zs ∧ ys.length = ℓ ∧
      (∀ p ∈ ys, Prime p ∧ P < 2 * p ∧ p ≤ P) ∧
      ys.prod ∣ xs.prod ∧ ys.prod ≤ P ^ ℓ ∧ P ^ ℓ ≤ 2 ^ ℓ * ys.prod ∧
      Q ≤ 2 ^ ℓ * ys.prod * P := by
  refine ⟨xs.take ℓ, xs.drop ℓ, (List.take_append_drop ℓ xs).symm,
    ?_, ?_, selectPrefix xs hlen hband hQ⟩
  · exact List.length_take.trans (Nat.min_eq_left hlen)
  · intro p hp
    have hx := List.mem_of_mem_take hp
    exact ⟨hprime p hx, hband p hx⟩

end Shell.Divisors
