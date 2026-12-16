import Shell

/-! Kernel-checked regression tests. Run with ./check.sh from this directory. -/
open Shell Shell.Examples

-- The square and the two orders of the neighbouring product.
example : primes 31 = [17, 19, 23, 29, 31] := by decide
example : 529 ∈ products 31 2 := by decide
example : nearby 31 2 529 2 = [527] := by decide
example : Bridge.candidates 529 2 (products 31 1) (Bridge.commonFactors 529 2) =
    [527, 527] := by decide
example : upper 31 1 529 2 = 2 := by decide
example : (nearby 31 2 529 2).length ≤ upper 31 1 529 2 :=
  verified_count 529 2 (by decide) (by decide)

example : [[17, 31], [31, 17]].length ≤ upper 31 1 529 2 * Multiplicity.factorial 2 := by
  apply Ordered.ordered_count (by decide) (by decide) _ (by decide)
  · simp
  · simp [← primeCheck_iff] <;> decide
  · simp <;> decide
  · simp <;> decide

-- Nontrivial common factor and the sharper bound D/g.
example : ClosePairs.Reduction 77 42 35 7 11 6 5 :=
  ClosePairs.reduce (by decide) (by decide) (by decide)
example : Counting.progressionCount 11 5 [2,3,6] = 6 := by decide
example : nearby 31 2 529 0 = [] := by decide
example : upper 31 1 529 0 = 0 := by decide

-- The endpoint d is included. Extending the support by one destroys injectivity.
example : ∀ i ∈ [1,2,3,4,5], ∀ j ∈ [1,2,3,4,5], i%5 = j%5 ↔ i = j := by decide
example : 1%5 = 6%5 ∧ 1 ≠ 6 := by decide

-- Two real characters modulo three, with a unit coefficient at 1 and weight 2 at 2.
-- The principal sum has size 3, so the bound M = 1 can only apply after selection.
private def coeff (i : Nat) : Rat := if i = 1 then 1 else 2
private def gram (nonprincipal : Bool) (i j : Nat) : Rat :=
  if nonprincipal && i != j then -1 else 1
private def size (nonprincipal : Bool) : Rat := if nonprincipal then 1 else 3

example :
    Finite.total [false,true] (fun χ => if χ then (1/2 : Rat) * size χ ^ 5 else 0) ≤
    (1 : Rat) ^ (5-2*1) * Finite.total [1,2] (fun i => coeff i ^ 2) := by
  apply Moment.fixed_modulus (d := 3) (u := 5) (v := 1) (by decide)
    [1,2] (by decide) (by decide) coeff [false,true] id (fun _ => 1/2)
    size gram 1 (by decide)
  · intros; grind
  · decide
  · decide
  · intro χ _
    cases χ <;> simp [size, Moment.quadratic, coeff, gram] <;> grind
  · intro i hi j hj
    simp at hi hj
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [gram, Moment.kernel, Nat.gcd] <;> grind

-- Strict inequalities in the main and short parameter choices.
example : ∃ s : Rat, 2*(249/1000) < s ∧ s < 1/2 :=
  ((Margins.main_range _).mp (by grind)).2
example : ¬∃ s : Rat, 2*(1/4) < s ∧ s < 1/2 := by grind
example : ¬∃ s : Rat, 2*(1/10) < s ∧ s < 1/5 := by grind

-- A sample equal to a bin boundary is charged exactly once.
example : Bins.tail [1,2,2,3] (fun _ => (1 : Rat)) id 2 = 1 := by
  simp [Bins.tail]; grind
example : Bins.bin [1,2,2,3] (fun _ => (1 : Rat)) id 1 2 = 4 := by
  simp [Bins.bin]; grind

-- Count the full ordered square, including repeated primes, both orientations
-- of unequal neighbours, and distinct orderings of equal products.
set_option maxRecDepth 4096 in
example : (Aggregate.closePairs 31 2 2).length = 49 := by decide +kernel
example : Aggregate.progressions 31 1 2 2 = 10 := by decide +kernel
example : Aggregate.maskSum 31 2 1 2 = 10 := by decide +kernel
example : (Aggregate.closePairs 31 2 2).length ≤ 90 := by
  have h := Aggregate.total_sum (P := 31) (r := 2) (ℓ := 1) (D := 2)
    (by decide) (by decide)
  exact Nat.le_trans h (by decide +kernel)

-- Floor the real band edge 31.5 and the enlarged upper endpoint 63
-- separately. In particular the result covers d = 17².
private theorem cuts : Sizes.Tests 31 63 5 2 1 2 :=
  Sizes.of_endpoints (x := (63/2 : Rat)) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
example : 63^1 ≤ 289 := cuts.cut 289 (by decide)
example : 2 ≤ 5 ∧ 2*1 ≤ 5 := cuts.survive (j := 0) (by decide) (by decide) (by decide)

example : 2*(249/1000 : Rat) < 249/1000 + 1/4 :=
  (Exponents.v03 (249/1000 : Rat) (by grind) (by grind)).2.2.1
