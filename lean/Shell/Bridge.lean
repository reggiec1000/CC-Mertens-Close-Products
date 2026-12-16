import Shell.ClosePairs
import Shell.Counting
import Shell.Factors

/-!
# From the original products to the congruence count (§3.2)

Orient a pair with the larger integer first. Fix that integer n and count
distinct smaller integers, before paying for orderings of the second tuple.
All quantities here are natural numbers. The finite size condition replaces
the asymptotic check that sufficiently many prime factors survive cancellation.
-/

namespace Shell.Bridge

/-- A list of r primes in the half-open band (P/2, P], with repetitions. -/
def BandProduct (P r n : Nat) : Prop :=
  ∃ xs : List Nat, xs.length = r ∧ xs.prod = n ∧
    (∀ p ∈ xs, Factors.IsPrime p) ∧ (∀ p ∈ xs, P < 2*p ∧ p ≤ P)

/-- An upper bound for g times the desired lower bound for b' suffices.
Here the common factor is at most D and n' is at least P^r / 2^r. -/
theorem surviving_size {n m g b b' h P r D ℓ : Nat}
    (red : ClosePairs.Reduction n m D g b b' h)
    (band : BandProduct P r m) (room : 2^r * D * P^ℓ ≤ P^r) :
    P^ℓ ≤ b' := by
  obtain ⟨xs, hlen, hprod, _, hp⟩ := band
  have lower := (Divisors.prodBounds xs hp).2
  rw [hlen, hprod, red.right, ← Nat.mul_assoc] at lower
  have hg := Nat.mul_le_mul_left (2^r) red.g_le
  exact Nat.le_of_mul_le_mul_left
    (Nat.le_trans (Nat.mul_le_mul_right _ hg) (Nat.le_trans room lower))
    (Nat.mul_pos (Nat.pow_pos (by decide)) red.g_pos)

/-- Cancel the gcd, split the prime factors and obtain a valid modulus
in the required size range and a reduced residue class. -/
theorem witness {n m g b b' h P r D ℓ Q : Nat}
    (red : ClosePairs.Reduction n m D g b b' h)
    (band : BandProduct P r m) (hp : 1 < P)
    (room : 2^r * D * P^ℓ ≤ P^r) (hQ : Q ≤ P^(ℓ+1)) :
    ∃ d, BandProduct P ℓ d ∧ d ∣ b' ∧ d ≤ P^ℓ ∧ Q ≤ 2^ℓ * d * P ∧
      Nat.gcd h d = 1 ∧ b % d = h % d := by
  have lower := surviving_size red band room
  obtain ⟨xs, _, hprod, hpr, hb⟩ := band
  have hd : b' ∣ xs.prod := ⟨g, by rw [hprod, red.right, Nat.mul_comm]⟩
  obtain ⟨ys, hy, hypr, hyb⟩ := Factors.ofDvd xs hpr hb hd
  have hlen := Factors.lengthLower (ℓ := ℓ) ys hp hyb (by rw [hy]; exact lower)
  obtain ⟨zs, _, _, hzl, hzb, hdiv, hi, _, hlo⟩ :=
    Divisors.selectFactors ys hlen hypr hyb hQ
  rw [hy] at hdiv
  exact ⟨zs.prod, ⟨zs, hzl, rfl, fun p h => (hzb p h).1, fun p h => (hzb p h).2⟩,
    hdiv, hi, hlo, (red.residue hdiv).2⟩

/-- Only candidate common factors dividing n and at most D are needed. -/
def commonFactors (n D : Nat) : List Nat :=
  (List.range (D+1)).filter fun g => decide (0 < g ∧ g ∣ n)

/-- The list is deliberately allowed to overcount an integer once per witness. -/
def candidates (n D : Nat) (mods gs : List Nat) : List Nat :=
  gs.flatMap fun g => mods.flatMap fun d =>
    (Counting.offsets (n/g) (D/g) d).map fun h => g * (n/g - h)

theorem count_candidates (n D : Nat) (mods gs : List Nat) :
    (candidates n D mods gs).length =
      (gs.map fun g => Counting.progressionCount (n/g) (D/g) mods).sum := by
  simp [candidates, Counting.progressionCount, List.length_flatMap]

/-- For one fixed n, count all distinct smaller band products in [n-D,n).
The list of moduli must cover the ℓ-factor products. The bound uses the
sharper offset limit D/g, permits extra moduli, and pays nothing for b'/d. -/
theorem close_count {P r n D ℓ : Nat} {rights mods : List Nat}
    (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (nd : rights.Nodup)
    (eligible : ∀ m ∈ rights, 0 < m ∧ m < n ∧ n - m ≤ D ∧ BandProduct P r m)
    (cover : ∀ d, BandProduct P ℓ d → d ∈ mods) :
    rights.length ≤ ((commonFactors n D).map fun g =>
      Counting.progressionCount (n/g) (D/g) mods).sum := by
  rw [← count_candidates]
  apply nd.length_le_of_subset
  intro m hm
  obtain ⟨hmpos, hlt, hclose, hband⟩ := eligible m hm
  have red := ClosePairs.reduce hmpos hlt hclose
  obtain ⟨d, hmod, _, _, _, hcop, hres⟩ :=
    witness red hband hp room (Nat.le_refl _)
  have hg : Nat.gcd n m ∈ commonFactors n D := by
    unfold commonFactors
    rw [List.mem_filter, List.mem_range, Nat.lt_succ_iff, decide_eq_true_iff]
    exact ⟨red.g_le, red.g_pos, Nat.gcd_dvd_left n m⟩
  refine List.mem_flatMap.mpr ⟨_, hg, List.mem_flatMap.mpr ⟨d, cover d hmod, ?_⟩⟩
  exact List.mem_map.mpr ⟨_, Counting.mem_offsets.mpr
    ⟨red.h_pos, red.h_le_div, hcop, hres⟩,
    (congrArg (Nat.gcd n m * ·) red.recover.symm).trans red.right.symm⟩

end Shell.Bridge
