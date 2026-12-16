import ShellAnalysis.Paper2PointData
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-! # Paper 2, Theorem 5. The Möbius coefficients

Mathlib's Möbius function has both properties required of the
complex-valued sequence in the pointwise estimate. -/
noncomputable section
namespace ShellAnalysis.Paper2

def pointMobius (n : ℕ) : ℂ := (ArithmeticFunction.moebius n : ℤ)

theorem pointMobius_mult : PointMult pointMobius := by
  intro d m _ _ hcop
  unfold pointMobius
  rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hcop,Int.cast_mul]

theorem pointMobius_norm (n : ℕ) : ‖pointMobius n‖ ≤ 1 := by
  unfold pointMobius
  rcases ArithmeticFunction.moebius_eq_or n with h|h|h <;> simp [h]

end ShellAnalysis.Paper2
