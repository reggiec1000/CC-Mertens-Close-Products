import ShellAnalysis.EnergyBands07
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.List.Permutation
import Mathlib.Data.Nat.Factors

/-! # Counting ordered representations of a prime product

Fix one tuple with product n. Unique factorization puts every other
tuple with that product among the permutations of the witness list.
Repeated factors can only reduce the number of distinct orderings.
-/
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

theorem band_orderings {ps : Finset ℕ} {n r : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hn : n ∈ bandProducts ps r) :
    ((bandTuples ps r).filter fun p => (∏ i, p i) = n).card ≤ r.factorial := by
  have hperm (p : Fin r → ℕ) (h : p ∈ bandTuples ps r) (he : (∏ i, p i) = n) :
      (List.ofFn p).Perm n.primeFactorsList := by
    apply Nat.primeFactorsList_unique ((Fin.prod_ofFn p).trans he)
    exact List.forall_mem_ofFn_iff.mpr fun i => hp _ (Fintype.mem_piFinset.mp h i)
  obtain ⟨g,hg,hgn⟩ := mem_image.mp hn
  let L := (List.ofFn g).permutations
  have hcard : L.toFinset.card ≤ r.factorial := by
    simpa only [L, List.length_permutations, List.length_ofFn] using L.toFinset_card_le
  refine le_trans ?_ hcard
  apply card_le_card_of_injOn List.ofFn
  · intro p h
    obtain ⟨h,he⟩ := mem_filter.mp h
    exact List.mem_toFinset.mpr (List.mem_permutations.mpr
      ((hperm p h he).trans (hperm g hg hgn).symm))
  · exact List.ofFn_injective.injOn

end ShellAnalysis.V08
