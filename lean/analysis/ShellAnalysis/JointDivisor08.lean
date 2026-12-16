import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.2. A divisor in the modulus window

Among the partial products exceeding Q/P, the first has size at most Q
since each new factor is at most P. The empty product is allowed when
Q < P. The strict lower endpoint requires P > 1.
-/
namespace ShellAnalysis.V08
open Finset V07

private theorem partial_divisor {P Q : ℝ} (hP : 0 < P) (hQ : 1 ≤ Q)
    {k : ℕ} (p : Fin k → ℕ) (hp : ∀ i, (p i:ℝ) ≤ P) (s : Finset (Fin k))
    (h : Q/P < ((∏ i ∈ s, p i : ℕ):ℝ)) :
    ∃ d : ℕ, d ∣ ∏ i ∈ s, p i ∧ Q/P < (d:ℝ) ∧ (d:ℝ) ≤ Q := by
  induction s using Finset.induction_on with
  | empty =>
    rw [prod_empty] at h
    exact ⟨1,one_dvd _,h,by simpa only [Nat.cast_one] using hQ⟩
  | @insert i s hi ih =>
    rw [prod_insert hi] at h ⊢
    rcases lt_or_ge (Q/P) ((∏ j ∈ s, p j : ℕ):ℝ) with hs|hs
    · obtain ⟨d,hd,hlo,hup⟩ := ih hs
      exact ⟨d,dvd_mul_of_dvd_right hd _,hlo,hup⟩
    · refine ⟨_,dvd_refl _,h,?_⟩
      rw [Nat.cast_mul,mul_comm]
      exact (mul_le_mul_of_nonneg_left (hp i) (Nat.cast_nonneg _)).trans
        ((le_div_iff₀ hP).mp hs)

theorem joint_divisor {ps : Finset ℕ} {P Q : ℝ} (hP : 1 < P) (hQ : 1 ≤ Q)
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P) {k y : ℕ}
    (hy : y ∈ bandProducts ps k) (hsize : Q ≤ (y:ℝ)) :
    ∃ d ∈ jointDivisors ps P Q, d ∣ y := by
  have hP₀ := zero_lt_one.trans hP
  have hQ₀ := zero_lt_one.trans_le hQ
  obtain ⟨p,hp',rfl⟩ := mem_image.mp hy
  have hmem (i : Fin k) : p i ∈ ps := Fintype.mem_piFinset.mp hp' i
  obtain ⟨d,hd,hlo,hup⟩ := partial_divisor hP₀ hQ p (fun i => (hp _ (hmem i)).2) univ
    ((div_lt_self hQ₀ hP).trans_le hsize)
  have hd₀ : 0 < d := Nat.cast_pos.mp ((div_pos hQ₀ hP₀).trans hlo)
  refine ⟨d,mem_filter.mpr ⟨mem_Icc.mpr ⟨hd₀,Nat.le_floor hup⟩,hlo,?_⟩,hd⟩
  intro q hq
  have hprime := Nat.prime_of_mem_primeFactors hq
  obtain ⟨i,_,hi⟩ := (hprime.prime.dvd_finsetProd_iff _).mp
    ((Nat.dvd_of_mem_primeFactors hq).trans hd)
  have he : q = p i := ((Nat.dvd_prime (hp _ (hmem i)).1).mp hi).resolve_left hprime.ne_one
  exact he.symm ▸ hmem i

end ShellAnalysis.V08
