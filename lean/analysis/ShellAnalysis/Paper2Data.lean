import ShellAnalysis.Energy07

/-! # Statements from Paper 2 used by the Mertens application

The interval [1/3,2/3] of counting exponents corresponds to the compact
interval [3/2,3] for the smoothness parameter. All sets consist of
distinct natural numbers. The energy is exactly the one in Paper 1.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset

def products (B C : Finset ℕ) : Finset ℕ :=
  (B ×ˢ C).image fun p => p.1 * p.2

/-- The single instance of Theorem 1 used below:
σ = 1/8, K = 8, β = 1/3. -/
def ProductEstimate : Prop :=
  ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ N : ℝ in atTop,
    ∀ B C : Finset ℕ, (B.card:ℝ) = N →
    (∀ n ∈ B, N^((1:ℝ)+1/8) ≤ (n:ℝ) ∧ (n:ℝ) ≤ N^(8:ℝ)) →
    N^(1/8:ℝ) ≤ (C.card:ℝ) →
    (∀ n ∈ C, 1 ≤ n ∧ (n:ℝ) ≤ N^(8:ℝ)) →
    (∀ d : ℕ, 1 ≤ d → (d:ℝ) ≤ N^(8:ℝ) →
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^((1:ℝ)+η) * (d:ℝ)^(-(1:ℝ)/3)) →
    V07.energy (products B C) ≤ (N * C.card)^3 * N^(-ρ)

/-- Theorem 2 in the uniform range used by the companion paper. -/
def DivisorClosed : Prop :=
  ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, 1/3 ≤ α → α ≤ 2/3 → ∀ S A : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) →
    (∀ U : ℝ, 1 ≤ U → U ≤ X →
      ((S.filter fun n : ℕ => (n:ℝ) ≤ U).card : ℝ) ≤ U^α * X^η) →
    A ⊆ S →
    (∀ n ∈ A, X^(1/2:ℝ) < (n:ℝ) → ∃ d : ℕ, d ∣ n ∧
      X^((1:ℝ)/2-η) < (d:ℝ) ∧ (d:ℝ) ≤ X^(1/2:ℝ)) →
    V07.energy A ≤ X ^ (3*α-ρ)

end ShellAnalysis.Paper2
