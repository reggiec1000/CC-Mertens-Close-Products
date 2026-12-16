import ShellAnalysis.EnergyBands07

/-!
# Ordered multiplicities in the critical band

Instead of the factorial, use v^v. Every factor of every tuple with
product n occurs in a single witness tuple. This weaker bound still
has v J ≤ H, so it costs no additional power of X.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset ShellAnalysis.V07

private theorem factor_mem {v p : ℕ} (g : Fin v → ℕ) (hp : Nat.Prime p)
    (hg : ∀ j, Nat.Prime (g j)) (s : Finset (Fin v)) (hd : p ∣ ∏ j ∈ s, g j) :
    ∃ i, g i = p := by
  induction s using Finset.induction_on with
  | empty => simp only [prod_empty, Nat.dvd_one] at hd; exact (hp.ne_one hd).elim
  | @insert a s ha ih =>
    rw [prod_insert ha] at hd
    rcases hp.dvd_mul.mp hd with h|h
    · exact ⟨a, ((Nat.dvd_prime_two_le (hg a) hp.two_le).mp h).symm⟩
    · exact ih h

theorem ordered_count {ps : Finset ℕ} {n v : ℕ} (hp : ∀ p ∈ ps, Nat.Prime p)
    (hn : n ∈ bandProducts ps v) :
    ((bandTuples ps v).filter fun p => (∏ i, p i) = n).card ≤ v^v := by
  obtain ⟨g,hg,rfl⟩ := mem_image.mp hn
  have hg' (i : Fin v) := hp (g i) (Fintype.mem_piFinset.mp hg i)
  have hsub : ((bandTuples ps v).filter fun p => (∏ i, p i) = ∏ i, g i) ⊆
      bandTuples (univ.image g) v := by
    intro p h
    obtain ⟨h,hprod⟩ := mem_filter.mp h
    apply Fintype.mem_piFinset.mpr
    intro j
    have hd : p j ∣ ∏ i, g i := hprod ▸ dvd_prod_of_mem p (mem_univ j)
    obtain ⟨i,hi⟩ := factor_mem g (hp (p j) (Fintype.mem_piFinset.mp h j)) hg' univ hd
    exact mem_image.mpr ⟨i,mem_univ _,hi⟩
  refine (card_le_card hsub).trans ?_
  rw [bandTuples, Fintype.card_piFinset_const]
  exact Nat.pow_le_pow_left (card_image_le.trans_eq (by simp)) _

theorem coefficient_max {ps : Finset ℕ} {J a ε : ℝ} {v : ℕ}
    (hp : ∀ p ∈ ps, Nat.Prime p) (hJ : 0 < J) (ha : 0 < a) (he : 4/J ≤ ε)
    (hlo : ∀ p ∈ ps, exp (a*(1-4/J)) ≤ (p:ℝ)) (hv : (v:ℝ)*J ≤ exp J)
    (n : ℕ) (hn : n ∈ bandProducts ps v) :
    bandCoefficient ps J v n ≤ ((exp a)^v) ^ (J/a-1+ε) := by
  let R := exp (a*(1-4/J))
  have hR : 0 < R := exp_pos _
  let s := (bandTuples ps v).filter fun p => (∏ i, p i) = n
  have hsize : (s.card:ℝ) ≤ (v:ℝ)^v := by exact_mod_cast ordered_count hp hn
  calc
    _ ≤ ∑ _p ∈ s, (J/R)^v := by
      apply sum_le_sum
      intro p h
      have hmem := (mem_filter.mp h).1
      simpa only [prod_const, card_univ, Fintype.card_fin] using
        (prod_le_prod₀ (s := univ) (f := fun i => J / (p i : ℝ))
          (g := fun _ => J/R) (fun _ _ => by positivity)
          (fun i _ => div_le_div_of_nonneg_left hJ.le hR
            (hlo _ (Fintype.mem_piFinset.mp hmem i))))
    _ ≤ (v:ℝ)^v * (J/R)^v := by
      rw [sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hsize (by positivity)
    _ ≤ (exp J / R)^v := by
      rw [← mul_pow, ← mul_div_assoc]
      exact pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hv hR.le) _
    _ ≤ _ := by
      unfold R
      rw [← exp_sub, ← exp_natCast_mul, rpow_def_of_pos (by positivity), log_pow, log_exp]
      apply exp_le_exp.mpr
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
      rw [mul_add, mul_sub a (J/a), mul_div_cancel₀ _ ha.ne']
      linarith [mul_le_mul_of_nonneg_left he ha.le]

end ShellAnalysis.V08
