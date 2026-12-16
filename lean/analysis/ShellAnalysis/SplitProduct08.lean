import ShellAnalysis.BandPairs08
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Factors

/-! # Paper 1, §4. Splitting a prime product in a fixed band

Unique factorization determines the length, including repeated factors.
Every divisor and its complementary factor again belong to the same
band, at lengths that add to the original length.
-/
namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

private theorem list_in_band {ps : Finset ℕ} (L : List ℕ) (h : ∀ p ∈ L, p ∈ ps) :
    L.prod ∈ bandProducts ps L.length := by
  refine mem_image.mpr ⟨L.get, Fintype.mem_piFinset.mpr fun i => h _ (List.get_mem L i), ?_⟩
  exact (Fin.prod_ofFn L.get).symm.trans (congrArg List.prod (List.ofFn_get L))

private theorem band_factors {ps : Finset ℕ} {r n : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hn : n ∈ bandProducts ps r) :
    n ≠ 0 ∧ n.primeFactorsList.length = r ∧ ∀ p ∈ n.primeFactorsList, p ∈ ps := by
  obtain ⟨f,hf,hfn⟩ := mem_image.mp hn
  have hmem : ∀ p ∈ List.ofFn f, p ∈ ps :=
    List.forall_mem_ofFn_iff.mpr (fun i => Fintype.mem_piFinset.mp hf i)
  have hperm := Nat.primeFactorsList_unique ((Fin.prod_ofFn f).trans hfn)
    (fun p h => hp p (hmem p h))
  have hpos : 0 < ∏ i, f i := prod_pos fun i _ => (hp _ (Fintype.mem_piFinset.mp hf i)).pos
  exact ⟨(hpos.trans_eq hfn).ne', hperm.length_eq.symm.trans (List.length_ofFn (f := f)),
    fun p h => hmem p (hperm.mem_iff.mpr h)⟩

theorem band_length {ps : Finset ℕ} {r n : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hn : n ∈ bandProducts ps r) : n.primeFactorsList.length = r :=
  (band_factors hp hn).2.1

theorem band_divisor {ps : Finset ℕ} {r n g : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hn : n ∈ bandProducts ps r) (hg : g ∣ n) :
    ∃ c ≤ r, g ∈ bandProducts ps c ∧ n/g ∈ bandProducts ps (r-c) := by
  obtain ⟨hn₀,hlen,hmem⟩ := band_factors hp hn
  have aux {d : ℕ} (hd : d ∣ n) : d ∈ bandProducts ps d.primeFactorsList.length := by
    have hs := Nat.primeFactorsList_sublist_of_dvd hd hn₀
    have h := list_in_band d.primeFactorsList (fun p h => hmem p (hs.subset h))
    rwa [Nat.prod_primeFactorsList (ne_zero_of_dvd_ne_zero hn₀ hd)] at h
  have hd : n/g ∣ n := ⟨g, (Nat.mul_div_cancel' hg).symm.trans (Nat.mul_comm _ _)⟩
  have hs := (Nat.perm_primeFactorsList_mul (ne_zero_of_dvd_ne_zero hn₀ hg)
    (ne_zero_of_dvd_ne_zero hn₀ hd)).length_eq
  rw [Nat.mul_div_cancel' hg, hlen, List.length_append] at hs
  refine ⟨g.primeFactorsList.length, by omega, aux hg, ?_⟩
  rw [show r - g.primeFactorsList.length = (n/g).primeFactorsList.length by omega]
  exact aux hd

/-- Taking an initial segment needs no primality assumption. -/
theorem band_prefix {ps : Finset ℕ} {r ℓ n : ℕ} (hn : n ∈ bandProducts ps r) (hl : ℓ ≤ r) :
    ∃ d ∈ bandProducts ps ℓ, d ∣ n := by
  obtain ⟨f,hf,hfn⟩ := mem_image.mp hn
  have hmem : ∀ p ∈ List.ofFn f, p ∈ ps :=
    List.forall_mem_ofFn_iff.mpr (fun i => Fintype.mem_piFinset.mp hf i)
  have hs := List.take_sublist ℓ (List.ofFn f)
  have h := list_in_band ((List.ofFn f).take ℓ) (fun p h => hmem p (hs.subset h))
  rw [List.length_take, List.length_ofFn, min_eq_left hl] at h
  exact ⟨_,h, hs.prod_dvd_prod.trans (dvd_of_eq ((Fin.prod_ofFn f).trans hfn))⟩

end ShellAnalysis.V08
