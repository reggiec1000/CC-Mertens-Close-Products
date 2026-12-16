import ShellAnalysis.JointData08
import ShellAnalysis.BandOrder08
import Mathlib.Data.Nat.GCD.BigOperators

/-! # Paper 1, §6.2. Multiplicity of products over disjoint prime bands

Equal products agree separately in each band. Consequently the number
of tuples representing any integer is bounded by the product of the
within-band factorials, even with repeated primes or empty bands.
-/

namespace ShellAnalysis.V08
open Finset ShellAnalysis.V07

private theorem joint_band_dvd {n : ℕ} {ps : Fin n → Finset ℕ} {r : Fin n → ℕ}
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p) (hd : Pairwise (fun i j => Disjoint (ps i) (ps j)))
    {x y : ∀ i, Fin (r i) → ℕ} (hx : x ∈ jointTuples ps r) (hy : y ∈ jointTuples ps r)
    (he : jointProd x = jointProd y) (i : Fin n) :
    (∏ j, x i j) ∣ ∏ j, y i j := by
  have hc : Nat.Coprime (∏ j, x i j) (∏ k ∈ univ.erase i, ∏ j, y k j) := by
    refine Nat.coprime_prod_right_iff.mpr fun k hk => ?_
    refine Nat.coprime_prod_left_iff.mpr fun j _ => ?_
    refine Nat.coprime_prod_right_iff.mpr fun t _ => ?_
    have hxi : x i j ∈ ps i := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hx i) j
    have hyk : y k t ∈ ps k := Fintype.mem_piFinset.mp (Fintype.mem_piFinset.mp hy k) t
    apply (Nat.coprime_primes (hp i _ hxi) (hp k _ hyk)).mpr
    exact disjoint_iff_ne.mp (hd (ne_of_mem_erase hk).symm) _ hxi _ hyk
  apply hc.dvd_of_dvd_mul_right
  rw [mul_prod_erase univ (fun k => ∏ j, y k j) (mem_univ i)]
  change (∏ j, x i j) ∣ jointProd y
  rw [← he]
  exact dvd_prod_of_mem (fun k => ∏ j, x k j) (mem_univ i)

theorem joint_count {n : ℕ} {ps : Fin n → Finset ℕ} (r : Fin n → ℕ)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j))) (N : ℕ) :
    ((jointTuples ps r).filter (fun p => jointProd p = N)).card ≤ ∏ i, (r i).factorial := by
  let S := (jointTuples ps r).filter (fun p => jointProd p = N)
  rcases S.eq_empty_or_nonempty with h|⟨y,hy⟩
  · change S.card ≤ _
    rw [h,card_empty]
    exact Nat.zero_le _
  obtain ⟨hy,hyn⟩ := mem_filter.mp hy
  let F := fun i => (bandTuples (ps i) (r i)).filter (fun p => (∏ j, p j) = ∏ j, y i j)
  have hsub : S ⊆ Fintype.piFinset F := by
    intro x hx
    obtain ⟨hx,hxn⟩ := mem_filter.mp hx
    have he := hxn.trans hyn.symm
    refine Fintype.mem_piFinset.mpr fun i => mem_filter.mpr
      ⟨Fintype.mem_piFinset.mp hx i, Nat.dvd_antisymm ?_ ?_⟩
    · exact joint_band_dvd hp hd hx hy he i
    · exact joint_band_dvd hp hd hy hx he.symm i
  refine (card_le_card hsub).trans ?_
  rw [Fintype.card_piFinset]
  refine prod_le_prod₀ (fun _ _ => Nat.zero_le _) fun i _ => ?_
  have hi : (∏ j, y i j) ∈ bandProducts (ps i) (r i) :=
    mem_image_of_mem (fun p => ∏ j, p j) (Fintype.mem_piFinset.mp hy i)
  exact band_orderings (hp i) hi

end ShellAnalysis.V08
