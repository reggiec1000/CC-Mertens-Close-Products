import ShellAnalysis.Paper2Rankin

/-! # Paper 2, Lemma 2.4. A weighted finite Rankin bound

Every eligible integer occurs in the finite product box. Its multiplicity
in that box can only increase the positive sum. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08 ShellAnalysis.CloseProducts

theorem smooth_weight_rankin {s P U : ℝ} (hs : 0 < s) (hp : 1 ≤ P) (hu : 1 ≤ U) :
    (∑ n ∈ smoothNumbers U P, (n:ℝ)^(-s)) ≤
      Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank s) := by
  let S := smoothNumbers U P
  let ps := Nat.primesLE ⌊P⌋₊
  let ℓ := (range (⌊U⌋₊+1)).sup fun n => n.primeFactorsList.length
  have hsub : S.toList ⊆ Shell.Rankin.box ℓ ps.toList := by
    intro n hn
    obtain ⟨hn₀,hnU,hprime⟩ := mem_smoothNumbers.mp (mem_toList.mp hn)
    have hn' := (Nat.le_floor_iff (zero_le_one.trans hu)).mpr hnU
    have hlen : n.primeFactorsList.length ≤ ℓ :=
      Finset.le_sup (f := fun a : ℕ => a.primeFactorsList.length)
        (mem_range.mpr (Nat.lt_succ_of_le hn'))
    rw [← Nat.prod_primeFactorsList (Nat.ne_of_gt hn₀)]
    apply Shell.Rankin.in_box hlen
    intro p h
    have hpr := Nat.prime_of_mem_primeFactorsList h
    exact mem_toList.mpr (Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (zero_le_one.trans hp)).mpr
        (hprime p hpr (Nat.dvd_of_mem_primeFactorsList h)),hpr⟩)
  calc
    _ = Shell.Finite.total S.toList (rank s) := by
      rw [Shell.Finite.total,sum_map_toList]
      rfl
    _ ≤ Shell.Finite.total (Shell.Rankin.box ℓ ps.toList) (rank s) :=
      Shell.Rankin.subset_le S.nodup_toList hsub
        (fun _ _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    _ ≤ _ := by
      apply Shell.Rankin.box_le
      · simp [rank]
      · intro m n
        rw [rank,Nat.cast_mul,Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
        rfl
      · intro p h
        have h₁ : (1:ℝ) < p := Nat.one_lt_cast.mpr (Nat.one_lt_of_mem_primesLE (mem_toList.mp h))
        exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
          Real.rpow_lt_one_of_one_lt_of_neg h₁ (neg_neg_of_pos hs)⟩

end ShellAnalysis.Paper2
