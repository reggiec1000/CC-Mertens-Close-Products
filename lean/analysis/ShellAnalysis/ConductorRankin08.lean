import ShellAnalysis.SplitProduct08
import ShellAnalysis.CloseProducts

/-! # Paper 1, §4.3. The Rankin sum above a fixed conductor

Division by f is injective on the selected moduli. Their complementary
factors still use only the original primes, so one finite Euler product
bounds the sum with no multiplicity loss.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07 ShellAnalysis.CloseProducts

theorem conductor_rankin {ps : Finset ℕ} {ℓ f : ℕ} {s : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hf : 0 < f) (hs : 0 < s) :
    (∑ d ∈ bandProducts ps ℓ, if f ∣ d then rank s (d/f) else 0) ≤
      Shell.Rankin.euler ps.toList (rank s) := by
  let D := (bandProducts ps ℓ).filter fun d => f ∣ d
  let Q := D.image (fun d => d/f)
  have hinj : Set.InjOn (fun d => d/f) D := by
    intro a ha b hb he
    obtain ⟨x, rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨y, rfl⟩ := (mem_filter.mp hb).2
    change f*x/f = f*y/f at he
    rw [Nat.mul_div_cancel_left _ hf, Nat.mul_div_cancel_left _ hf] at he
    rw [he]
  have hsub : Q.toList ⊆ Shell.Rankin.box ℓ ps.toList := by
    intro m hm
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_toList.mp hm)
    obtain ⟨hd,hfd⟩ := mem_filter.mp hd
    obtain ⟨c,_,_,hq⟩ := band_divisor hp hd hfd
    obtain ⟨u,hu,hprod⟩ := mem_image.mp hq
    rw [← hprod, ← Fin.prod_ofFn]
    apply Shell.Rankin.in_box (by rw [List.length_ofFn]; omega)
    intro p h
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
    exact mem_toList.mpr (Fintype.mem_piFinset.mp hu i)
  calc
    _ = Shell.Finite.total Q.toList (rank s) := by
      rw [Shell.Finite.total, sum_map_toList, ← sum_filter]
      exact (sum_image hinj).symm
    _ ≤ Shell.Finite.total (Shell.Rankin.box ℓ ps.toList) (rank s) :=
      Shell.Rankin.subset_le Q.nodup_toList hsub
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by
      apply Shell.Rankin.box_le
      · simp [rank]
      · intro m n
        rw [rank, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        rfl
      · intro p h
        have h₁ : (1:ℝ) < p := Nat.one_lt_cast.mpr (hp p (mem_toList.mp h)).one_lt
        exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
          Real.rpow_lt_one_of_one_lt_of_neg h₁ (neg_neg_of_pos hs)⟩

end ShellAnalysis.V08
