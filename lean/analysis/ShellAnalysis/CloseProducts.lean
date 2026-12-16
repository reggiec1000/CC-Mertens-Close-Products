import ShellAnalysis.Characters
import Shell.Sizes

/-!
# The finite close-product inequality with complex Dirichlet characters

Choose Rankin weights n^(-β) and the cutoff (P^ℓ)^β. Each modulus uses
the full character family with the principal character as its sole exception.
The character-sum hypothesis concerns only nonprincipal characters.
-/

noncomputable section

namespace ShellAnalysis.CloseProducts

open Shell Shell.Examples Shell.FixedModulus Shell.CloseMoment

variable {P L r ℓ v D : ℕ} {β X M ρ C E K W B : ℝ}

def rank (β : ℝ) (n : ℕ) : ℝ := (n : ℝ) ^ (-β)

def cutoff (P ℓ : ℕ) (β : ℝ) : ℝ := (P : ℝ) ^ ((ℓ : ℝ) * β)

theorem modulus_bounds {d : ℕ} (hd : d ∈ products P ℓ) : 0 < d ∧ d ≤ P ^ ℓ := by
  obtain ⟨xs, hlen, hprod, _, hb⟩ := (products_iff P ℓ d).mp hd
  have high := (Divisors.prodBounds xs hb).1
  have low := Sizes.lower_edge (P := P) xs (fun p hp => (hb p hp).1)
  rw [hlen, hprod] at low high
  exact ⟨Nat.pos_of_mul_pos_left ((Nat.pow_pos (Nat.succ_pos P)).trans_le low), high⟩

theorem rank_major {d : ℕ} (hβ : 0 < β) (hd : d ∈ products P ℓ) :
    1 ≤ cutoff P ℓ β * rank β d := by
  obtain ⟨hd0, hdl⟩ := modulus_bounds hd
  have hd' : 0 < (d : ℝ) := Nat.cast_pos.mpr hd0
  rw [cutoff, Real.rpow_natCast_mul (Nat.cast_nonneg P), rank, Real.rpow_neg hd'.le,
    ← div_eq_mul_inv, le_div_iff₀ (Real.rpow_pos_of_pos hd' β), one_mul, ← Nat.cast_pow]
  exact Real.rpow_le_rpow hd'.le (Nat.cast_le.mpr hdl) hβ.le

/-- A direct form of the weighted bound for any distinct list of close pairs.
The smoothing weights in S need no character hypotheses of their own. -/
theorem weighted (S : Smooth ℝ P L) (hp : 1 < P) (sizes : Sizes.Tests P L r ℓ v D)
    (hβ : 0 < β)
    (euler : Rankin.euler (primes P) (rank β) ≤ K)
    (major : Finite.total S.ps S.w ≤ X)
    (squares : Finite.total S.ps (fun p => S.w p ^ 2) ≤ C)
    (save : cutoff P ℓ β * ((Multiplicity.factorial v : ℝ) * C ^ v) ≤ E)
    (mass : ∀ d ∈ products P ℓ, 1 / (d.totient : ℝ) ≤ ρ)
    (nonprincipal : ∀ d ∈ products P ℓ, ∀ χ : DirichletCharacter ℂ d,
      χ ≠ 1 → ‖Characters.charSum S χ‖ ≤ M)
    (hX : 0 ≤ X) (hM : 0 ≤ M) (hρ : 0 ≤ ρ) (hK : 0 ≤ K) (hB : 0 ≤ B)
    (scalar : ∀ j u : ℕ, j + u = r → P^j ≤ 2^j * D →
      ((primes P).length : ℝ)^j * (D * envelope X M ρ (cutoff P ℓ β) E K u v) ≤ B)
    (pairs : List (List ℕ × List ℕ)) (nd : pairs.Nodup)
    (close : ∀ x ∈ pairs, x ∈ Aggregate.closePairs P r D)
    (weight : List ℕ × List ℕ → ℝ) (hw : 0 ≤ W)
    (bound : ∀ x ∈ pairs, weight x ≤ W) :
    Finite.total pairs weight ≤ W * (Multiplicity.factorial r : ℝ) *
      (((primes P).length : ℝ)^r + 2 * 2^r * B) := by
  let a : Estimates S ℓ v X M ρ (cutoff P ℓ β) E K := {
    rank := rank β
    one := by simp [rank]
    mul := fun m n => by
      rw [rank, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
      rfl
    small := fun p h => ⟨Real.rpow_nonneg (Nat.cast_nonneg p) _,
      Real.rpow_lt_one_of_one_lt_of_neg (Nat.one_lt_cast.mpr (mem_primes.mp h).1.1)
        (neg_lt_zero.mpr hβ)⟩
    major := fun _ hd => rank_major hβ hd
    euler := euler
    C := C
    squares := squares
    save := save
    X0 := hX
    M0 := hM
    ρ0 := hρ
    U0 := Real.rpow_nonneg (Nat.cast_nonneg P) _
    K0 := hK
  }
  have family : ∀ d ∈ products P ℓ, Data (DirichletCharacter ℂ d) S d X M ρ := by
    intro d hd
    let _ : NeZero d := ⟨(modulus_bounds hd).1.ne'⟩
    exact Characters.toData S (nonprincipal d hd) major (mass d hd)
  exact Sizes.weighted (idx := DirichletCharacter ℂ) a family hp sizes hB scalar
    pairs nd close weight hw bound

end ShellAnalysis.CloseProducts
