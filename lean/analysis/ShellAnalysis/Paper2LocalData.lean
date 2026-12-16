import ShellAnalysis.Paper2Wide
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Paper 2, §5. The finite Fourier sum and the family of reduced arcs. -/
noncomputable section
namespace ShellAnalysis.Paper2
open MeasureTheory V08

def arcSet (A : ℝ) : Finset (ℕ × ℕ) :=
  ((Finset.range (⌊A⌋₊+1)) ×ˢ (Finset.range (⌊A⌋₊+1))).filter fun x =>
    A/2 < (x.1:ℝ) ∧ (x.1:ℝ) ≤ A ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1

theorem mem_arcSet {A : ℝ} {x : ℕ × ℕ} :
    x ∈ arcSet A ↔ A/2 < (x.1:ℝ) ∧ (x.1:ℝ) ≤ A ∧ x.2 < x.1 ∧ Nat.Coprime x.2 x.1 := by
  rw [arcSet, Finset.mem_filter]
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  have ht := Nat.le_floor h.2.1
  exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le ht),
    Finset.mem_range.mpr (h.2.2.1.trans_le ht |>.trans (Nat.lt_succ_self _))⟩

def activeArcs (A : ℝ) (g u : ℕ) : Finset (ℕ × ℕ) :=
  (arcSet A).filter fun x => g ∣ x.1 ∧ Nat.Coprime u (x.1/g)

def center (x : ℕ × ℕ) : ℝ := (x.2:ℝ)/x.1

def shiftedCenter (m : ℕ) (x : ℕ × ℕ) : ℝ := Int.fract ((m:ℝ)*center x)

def trigPoly (D : Finset ℕ) (c : ℕ → ℂ) (v : ℝ) : ℂ :=
  ∑ d ∈ D, c d * Complex.exp ((2 * Real.pi * (d:ℝ) * v : ℝ) * Complex.I)

def localMass (s : Finset (ℕ × ℕ)) (h : ℝ) (F : (ℕ × ℕ) → ℝ → ℂ) : ℝ :=
  ∑ x ∈ s, ∫ t in Set.Icc (-h) h, ‖F x t‖^2

def localMeanSquare (X P A R : ℝ) (c : ℕ → ℂ) : ℝ :=
  localMass (arcSet A) (2*R/(A*X)) (fun x t => trigPoly (smoothNumbers X P) c (center x+t))

end ShellAnalysis.Paper2
