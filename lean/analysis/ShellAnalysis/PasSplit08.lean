import ShellAnalysis.PasData08
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Equiv.Fin.Basic

/-! # Paper 1, §6.1. Exact factorization of the discrepancy

Split each ordered tuple at two fixed positions. Grouping products
after the split preserves the reciprocal weights and all multiplicities.
The modulus and shift are fixed until after the three sums are combined.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset V07

private theorem pas_eval (ps : Finset ℕ) (k : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ bandProducts ps k, pasBand ps k n * f n) =
      ∑ p ∈ bandTuples ps k, (↑(∏ i, (1:ℝ) / p i) : ℂ) * f (∏ i, p i) := by
  have hmem : ∀ p ∈ bandTuples ps k, (∏ i, p i) ∈ bandProducts ps k :=
    fun _ hp => mem_image_of_mem (fun p : Fin k → ℕ => ∏ i, p i) hp
  rw [← sum_fiberwise_of_maps_to (g := fun p : Fin k → ℕ => ∏ i, p i) hmem]
  refine sum_congr rfl fun n _ => ?_
  unfold pasBand bandCoefficient
  rw [Complex.ofReal_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [(mem_filter.mp hp).2]

private theorem pas_append (ps : Finset ℕ) (i j : ℕ) (p : Fin (i+j) → ℕ) :
    p ∈ bandTuples ps (i+j) ↔
      (Fin.appendEquiv i j).symm p ∈ bandTuples ps i ×ˢ bandTuples ps j := by
  simp only [bandTuples, Fintype.mem_piFinset, mem_product, Fin.appendEquiv_symm_apply]
  constructor
  · exact fun h => ⟨fun _ => h _, fun _ => h _⟩
  · rintro ⟨h₁,h₂⟩ l
    exact Fin.addCases h₁ h₂ l

private theorem pas_add (ps : Finset ℕ) (i j : ℕ) (f : ℕ → ℂ) :
    (∑ n ∈ bandProducts ps (i+j), pasBand ps (i+j) n * f n) =
      ∑ m ∈ bandProducts ps i, pasBand ps i m *
        ∑ n ∈ bandProducts ps j, pasBand ps j n * f (m*n) := by
  rw [pas_eval, pas_eval]
  simp_rw [pas_eval ps j, mul_sum]
  rw [← sum_product']
  refine sum_equiv (Fin.appendEquiv i j).symm (pas_append ps i j) fun p _ => ?_
  rw [Fin.prod_univ_add, Fin.prod_univ_add p, Complex.ofReal_mul, mul_assoc]
  rfl

theorem pas_split (ps D : Finset ℕ) (i j k : ℕ) (L : ℝ) (t : ℤ) :
    shiftError ps D (i+j+k) L t =
      pasSum (bandProducts ps i) (bandProducts ps j) (bandProducts ps k) D
        (pasBand ps i) (pasBand ps j) (pasBand ps k) L t := by
  refine sum_congr rfl fun d _ => congrArg (fun z : ℂ => ‖z‖) ?_
  change (∑ n ∈ bandProducts ps (i+j+k), pasBand ps (i+j+k) n * shiftKernel d L t n) = _
  rw [pas_add ps (i+j) k, pas_add ps i j]
  simp only [mul_sum, mul_assoc]

end ShellAnalysis.V08
