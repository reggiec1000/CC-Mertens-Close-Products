import ShellAnalysis.Smooth08
import ShellAnalysis.CloseProducts
import Mathlib.NumberTheory.PrimeCounting

/-!
# Paper 2, Lemma 2.4. Rankin's bound for the actual smooth count

A smooth integer is represented by its list of prime factors, allowing
repetitions. The finite maximum length over all eligible integers is enough
for the list-based Euler majorant, so no asymptotic input is needed.
-/

noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08 ShellAnalysis.CloseProducts

theorem psi_rankin {s P U : ℝ} (hs : 0 < s) (hp : 1 ≤ P) (hu : 1 ≤ U) :
    (V08.psi U P : ℝ) ≤ U^s * Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank s) := by
  let S := smoothNumbers U P
  let ℓ := S.sup fun n => n.primeFactorsList.length
  rw [psi, ← length_toList]
  apply Shell.Rankin.count_le _ _ ℓ _ _ S.nodup_toList
  · intro n hn
    have hn' : n ∈ S := mem_toList.mp hn
    obtain ⟨hn₀,_,hprime⟩ := mem_smoothNumbers.mp hn'
    refine ⟨n.primeFactorsList, Finset.le_sup (f := fun a : ℕ => a.primeFactorsList.length)
      hn', ?_, Nat.prod_primeFactorsList (Nat.ne_of_gt hn₀)⟩
    intro p h
    have hpr := Nat.prime_of_mem_primeFactorsList h
    exact mem_toList.mpr (Nat.mem_primesLE.mpr
      ⟨(Nat.le_floor_iff (zero_le_one.trans hp)).mpr
        (hprime p hpr (Nat.dvd_of_mem_primeFactorsList h)), hpr⟩)
  · simp [rank]
  · intro m n
    rw [rank, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    rfl
  · intro p h
    have h₁ : (1:ℝ) < p := Nat.one_lt_cast.mpr (Nat.one_lt_of_mem_primesLE (mem_toList.mp h))
    exact ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _,
      Real.rpow_lt_one_of_one_lt_of_neg h₁ (neg_neg_of_pos hs)⟩
  · exact Real.rpow_nonneg (zero_le_one.trans hu) _
  · intro n hn
    obtain ⟨hn₀,hnU,_⟩ := mem_smoothNumbers.mp (mem_toList.mp hn)
    have hn' : (0:ℝ) < n := Nat.cast_pos.mpr hn₀
    rw [rank, Real.rpow_neg hn'.le, ← div_eq_mul_inv,
      le_div_iff₀ (Real.rpow_pos_of_pos hn' _), one_mul]
    exact Real.rpow_le_rpow hn'.le hnU hs.le

end ShellAnalysis.Paper2
