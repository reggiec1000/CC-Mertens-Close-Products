import ShellAnalysis.JointResidues08
import ShellAnalysis.CloseProducts

/-! # Paper 1, §6.1. A Rankin sum without a fixed factor count

Division by a common conductor preserves distinctness. A single finite
Euler product covers all complementary factors, even when the moduli
have different numbers of prime factors.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.CloseProducts

theorem shift_rankin {ps : Finset ℕ} {P Q s : ℝ} {f : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hf : 0 < f) (hs : 0 < s) :
    (∑ d ∈ jointDivisors ps P Q, if f ∣ d then rank s (d/f) else 0) ≤
      Shell.Rankin.euler ps.toList (rank s) := by
  let D := (jointDivisors ps P Q).filter fun d => f ∣ d
  let S := D.image (fun d => d/f)
  let ℓ := S.sup fun n => n.primeFactorsList.length
  have hinj : Set.InjOn (fun d => d/f) D := by
    intro a ha b hb he
    obtain ⟨x, rfl⟩ := (mem_filter.mp ha).2
    obtain ⟨y, rfl⟩ := (mem_filter.mp hb).2
    change f*x/f = f*y/f at he
    rw [Nat.mul_div_cancel_left _ hf, Nat.mul_div_cancel_left _ hf] at he
    rw [he]
  have hsub : S.toList ⊆ Shell.Rankin.box ℓ ps.toList := by
    intro m hm
    have hlen : m.primeFactorsList.length ≤ ℓ :=
      Finset.le_sup (f := fun n : ℕ => n.primeFactorsList.length) (mem_toList.mp hm)
    obtain ⟨d,hd,rfl⟩ := mem_image.mp (mem_toList.mp hm)
    obtain ⟨hd,hfd⟩ := mem_filter.mp hd
    obtain ⟨hI,_,hps⟩ := mem_filter.mp hd
    have hd₀ : 0 < d := (mem_Icc.mp hI).1
    have hdiv : d/f ∣ d := ⟨f, (Nat.div_mul_cancel hfd).symm⟩
    have h₀ : 0 < d/f := Nat.div_pos (Nat.le_of_dvd hd₀ hfd) hf
    rw [← Nat.prod_primeFactorsList h₀.ne']
    apply Shell.Rankin.in_box hlen
    intro p h
    exact mem_toList.mpr (hps (Nat.primeFactors_mono hdiv hd₀.ne' (List.mem_toFinset.mpr h)))
  calc
    _ = Shell.Finite.total S.toList (rank s) := by
      rw [Shell.Finite.total, sum_map_toList, ← sum_filter]
      exact (sum_image hinj).symm
    _ ≤ Shell.Finite.total (Shell.Rankin.box ℓ ps.toList) (rank s) :=
      Shell.Rankin.subset_le S.nodup_toList hsub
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
