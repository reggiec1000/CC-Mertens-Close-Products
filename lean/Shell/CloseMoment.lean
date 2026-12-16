import Shell.FixedModulus
import Shell.Rankin

/-!
# Finite weighted close-pair estimate for v03 §§3.2–3.4

Here the character sums are unnormalized. The product of the Rankin
scale U and the short-moment bound is controlled by E. The theorem
keeps every uniform numerical estimate explicit, including the bound on
the unselected characters. It takes no progression-count hypothesis.
-/
namespace Shell.CloseMoment
open Lean.Grind Shell.Finite Shell.FixedModulus Shell.Examples Shell.Coefficients
open Shell.Multiplicity
attribute [local instance] Semiring.natCast
variable {R : Type} [Field R] [LE R] [LT R] [Std.IsLinearOrder R]
  [Std.LawfulOrderLT R] [OrderedRing R]

/-- Parameters shared by all the cancellation lengths in one band.
The values X and M bound the actual sums, before dividing by A. -/
structure Estimates {P L : Nat} (S : Smooth R P L) (ℓ v : Nat)
    (X M ρ U E K : R) where
  rank : Nat → R
  one : rank 1 = 1
  mul : ∀ a b, rank (a*b) = rank a * rank b
  small : ∀ p ∈ primes P, 0 ≤ rank p ∧ rank p < 1
  major : ∀ n ∈ products P ℓ, 1 ≤ U * rank n
  euler : Rankin.euler (primes P) rank ≤ K
  C : R
  squares : total S.ps (fun p => S.w p ^ 2) ≤ C
  save : U * ((factorial v : R) * C^v) ≤ E
  X0 : 0 ≤ X
  M0 : 0 ≤ M
  ρ0 : 0 ≤ ρ
  U0 : 0 ≤ U
  K0 : 0 ≤ K

variable {P L ℓ v u r D : Nat} {S : Smooth R P L} {X M ρ U E K : R}
  {idx : Nat → Type}

theorem Estimates.card (a : Estimates S ℓ v X M ρ U E K) :
    ((products P ℓ).length : R) ≤ K * U := by
  have count := Rankin.products_le P ℓ a.rank U a.one a.mul a.small a.U0 a.major
  rw [CommSemiring.mul_comm K U]
  exact Std.le_trans count (OrderedRing.mul_le_mul_of_nonneg_left a.euler a.U0)

theorem Estimates.diagonal (a : Estimates S ℓ v X M ρ U E K) :
    0 ≤ cost S v ∧ U * cost S v ≤ E := by
  have hn := Progression.total_nonneg S.ps (fun p => S.w p ^ 2)
    (fun _ _ => OrderedRing.sq_nonneg)
  exact ⟨OrderedRing.mul_nonneg OrderedRing.natCast_nonneg (pow_nonneg hn v),
    Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
      (OrderedRing.mul_le_mul_of_nonneg_left (pow_mono hn a.squares v)
        OrderedRing.natCast_nonneg) a.U0) a.save⟩

/-- Post-cancellation bound with only scalar parameters left. -/
def envelope (X M ρ U E K : R) (u v : Nat) : R :=
  K * U * (X^u * ρ) + K * E * M^(u-2*v)

theorem progressions_le (a : Estimates S ℓ v X M ρ U E K)
    (F : ∀ d ∈ products P ℓ, Data (idx d) S d X M ρ)
    (hu : 2*v ≤ u) (cut : ∀ d ∈ products P ℓ, L^v ≤ d) :
    (Aggregate.progressions P ℓ D u : R) ≤ D * envelope X M ρ U E K u v := by
  apply Std.le_trans (progression_bound F hu cut a.M0 a.X0)
  apply OrderedRing.mul_le_mul_of_nonneg_left _ OrderedRing.natCast_nonneg
  exact cancel (cost S v) (X^u * ρ) (M^(u-2*v)) a.K0 a.diagonal.1
    (OrderedRing.mul_nonneg (pow_nonneg a.X0 u) a.ρ0)
    (pow_nonneg a.M0 _) a.card a.diagonal.2

/-- Full close-pair estimate. An upper bound on a *scalar expression*
uniform in j, u is sufficient. The estimate includes both orientations,
the diagonal, and every ordering, with no assumptions on the pair count. -/
theorem weighted {W B : R}
    (a : Estimates S ℓ v X M ρ U E K)
    (F : ∀ d ∈ products P ℓ, Data (idx d) S d X M ρ)
    (hp : 1 < P) (room : 2^r * D * P^ℓ ≤ P^r)
    (cut : ∀ d ∈ products P ℓ, L^v ≤ d)
    (hb : 0 ≤ B)
    (scalar : ∀ j u : Nat, j+u = r → P^j ≤ 2^j*D → ℓ ≤ u →
      2*v ≤ u ∧ ((primes P).length : R)^j * (D * envelope X M ρ U E K u v) ≤ B)
    (pairs : List (List Nat × List Nat)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, x ∈ Aggregate.closePairs P r D)
    (weight : List Nat × List Nat → R)
    (hw : 0 ≤ W) (bound : ∀ x ∈ pairs, weight x ≤ W) :
    total pairs weight ≤ W * (factorial r : R) * (((primes P).length : R)^r + 2 * 2^r * B) := by
  apply WeightedPairs.total_le hp room pairs nd close weight hw bound hb
  intro j u hlen hg hl
  obtain ⟨hu, he⟩ := scalar j u hlen hg hl
  exact Std.le_trans (OrderedRing.mul_le_mul_of_nonneg_left
    (progressions_le a F hu cut) (pow_nonneg OrderedRing.natCast_nonneg j)) he

end Shell.CloseMoment
