import ShellAnalysis.EdgeBands08
import ShellAnalysis.Nearby08

/-! # Paper 1, §6.2. Ordered tuples across several prime bands

The coordinate type depends on the band. A band of order zero has
one empty tuple, even if its prime set is empty. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07

def jointTuples {n : ℕ} (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) :=
  Fintype.piFinset fun i => bandTuples (ps i) (r i)

def jointProd {n : ℕ} {r : Fin n → ℕ} (p : ∀ i, Fin (r i) → ℕ) :=
  ∏ i, ∏ j, p i j

def jointSupport {n : ℕ} (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) :=
  (jointTuples ps r).image jointProd

def jointWeight {n : ℕ} {r : Fin n → ℕ} (β : ℕ → ℂ) (p : ∀ i, Fin (r i) → ℕ) :=
  ∏ i, ∏ j, scaled β (p i j)

def jointAmplitude {n : ℕ} (ps : Fin n → Finset ℕ) (r : Fin n → ℕ) (β : ℕ → ℂ) (N : ℕ) :=
  ∑ p ∈ (jointTuples ps r).filter (fun p => jointProd p = N), jointWeight β p

end ShellAnalysis.V08
