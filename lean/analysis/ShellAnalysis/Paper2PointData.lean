import ShellAnalysis.Paper2Local

/-! # Paper 2, Theorem 5. Multiplicative coefficients and finite bilinear sums

The Fourier sum only uses positive integers. Multiplicativity is required
only on coprime positive arguments. In particular no condition is imposed
on c(0), and the zero function is also allowed. -/
noncomputable section
namespace ShellAnalysis.Paper2

def PointMult (c : ℕ → ℂ) : Prop :=
  ∀ d m : ℕ, 0 < d → 0 < m → Nat.Coprime d m → c (d*m) = c d*c m

def pointWave (θ : ℝ) (d m : ℕ) : ℂ :=
  Complex.exp ((2 * Real.pi * ((d*m:ℕ):ℝ) * θ : ℝ) * Complex.I)

def pointBilinear (X θ : ℝ) (D M : Finset ℕ) (f b : ℕ → ℂ) : ℂ :=
  ∑ d ∈ D, f d * ∑ m ∈ M, if ((d:ℝ)*m ≤ X) then b m * pointWave θ d m else 0

end ShellAnalysis.Paper2
