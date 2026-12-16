import ShellAnalysis.ShiftSplit08
import ShellAnalysis.Dispersion07
import Mathlib.Data.Nat.Log

/-! # Paper 1, §6.1. Finite sums and the interval convention in Pascadi §3

The bin index uses n−1 so the interval is open on the left and closed
on the right. We use these intervals only for n ≥ 2. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07 Real

def pasSum (A B C D : Finset ℕ) (α β γ : ℕ → ℂ) (L : ℝ) (t : ℤ) : ℝ :=
  ∑ d ∈ D, ‖∑ m ∈ A, ∑ n ∈ B, ∑ l ∈ C, α m * β n * γ l * shiftKernel d L t (m*n*l)‖

def pasBand (ps : Finset ℕ) (k : ℕ) (n : ℕ) : ℂ := bandCoefficient ps 1 k n

def pasIndex (n : ℕ) := Nat.log 2 (n-1)

def pasBins (S : Finset ℕ) := S.image pasIndex

def pasPart (S : Finset ℕ) (i : ℕ) := S.filter fun n => pasIndex n = i

def PasInterval (A : Finset ℕ) (M : ℝ) : Prop :=
  ∀ m ∈ A, M < (m:ℝ) ∧ (m:ℝ) ≤ 2*M

end ShellAnalysis.V08
