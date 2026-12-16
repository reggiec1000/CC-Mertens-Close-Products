import ShellAnalysis.CoverData

/-! Convert each logarithmic strip of width at most log 2 to a dyadic
polynomial. The zero padding retains exactly the original primes. -/

noncomputable section
namespace ShellAnalysis
open Real Shell.Examples

theorem poly_size {P : ℕ} (hp : 16 ≤ P) {z : ℕ → ℂ}
    (hz : ∀ p ∈ primes P, ‖z p‖ ≤ 1) (t : ℝ) :
    ‖poly P (scaled z) t‖ ≤ 24 * √(P:ℝ) / log P := by
  have hp1 : 1 < (P:ℝ) := Nat.one_lt_cast.mpr (by omega)
  have hp0 := zero_lt_one.trans hp1
  have ha := log_pos hp1
  have hroot := sqrt_pos.mpr hp0
  unfold poly
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _p ∈ (primes P).toFinset, √(2/(P:ℝ)) := by
      apply Finset.sum_le_sum
      intro p h
      rw [norm_mul, norm_wave, mul_one]
      exact norm_scaled_le z hz p (List.mem_toFinset.mp h)
    _ ≤ (12 * P / log P) * (2 / √(P:ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul,
        List.toFinset_card_of_nodup (Shell.Aggregate.primes_nodup P),
        sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
      exact mul_le_mul (PrimeBounds.band_count hp)
        (div_le_div_of_nonneg_right (by norm_num [Real.sqrt_le_iff]) hroot.le)
        (by positivity) (by positivity)
    _ = _ := by field_simp; nlinarith [sq_sqrt hp0.le]

theorem strip_poly {a b c M : ℝ} {β : ℕ → ℂ} (hm : 0 < M) (hwidth : c-log 2 ≤ b)
    (hβ : ∀ p ∈ primeCutoff a, b < log p → ‖β p‖ ≤ M) :
    let P := ⌊exp c⌋₊
    ∃ z : ℕ → ℂ, (∀ p ∈ primes P, ‖z p‖ ≤ 1) ∧
      ∀ t, ‖strip a b c β t‖ = M * ‖poly P (scaled z) t‖ := by
  let P := ⌊exp c⌋₊
  let S := (primeCutoff a).filter (fun p : ℕ => b < log p ∧ log p ≤ c)
  have sub : S ⊆ (primes P).toFinset := by
    intro p h
    obtain ⟨h₀,h₁,h₂⟩ := Finset.mem_filter.mp h
    have hp := (mem_primeCutoff.mp h₀).1
    have hp' : 0 < (p:ℝ) := Nat.cast_pos.mpr hp.pos
    apply List.mem_toFinset.mpr
    refine mem_primes.mpr ⟨PrimeBounds.natPrime_iff.mp hp, ?_,
      Nat.le_floor ((log_le_iff_le_exp hp').mp h₂)⟩
    have hx := (lt_log_iff_exp_lt hp').mp (hwidth.trans_lt h₁)
    rw [exp_sub, exp_log (by norm_num : (0:ℝ) < 2)] at hx
    have hlt : (P:ℝ) < 2 * p := by linarith [Nat.floor_le (exp_pos c).le]
    exact_mod_cast hlt
  let z : ℕ → ℂ := fun p => if p ∈ S then β p / (M:ℂ) else 0
  refine ⟨z, ?_, ?_⟩
  · intro p _
    by_cases h : p ∈ S
    · obtain ⟨hp,hb,_⟩ := Finset.mem_filter.mp h
      simp only [z, ite_eq_left h, norm_div, Complex.norm_real, Real.norm_of_nonneg hm.le]
      exact (div_le_one hm).mpr (hβ p hp hb)
    · simp [z, h]
  · intro t
    have he : strip a b c β t = (M:ℂ) * poly P (scaled z) t := by
      unfold poly
      rw [← Finset.sum_subset sub (fun p _ hp => by simp [scaled, z, hp]), Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      have hM : (M:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
      simp only [scaled, z, ite_eq_left (show p ∈ S from hp)]
      rw [← mul_assoc, ← mul_div_assoc, mul_div_cancel₀ _ hM]
    rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hm.le]

end ShellAnalysis
