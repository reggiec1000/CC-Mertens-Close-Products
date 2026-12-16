import ShellAnalysis.SharpTail08

/-! # Paper 1, §6.3. A finite mesh for simultaneous large values

Cap the normalized magnitudes at the target itself. If any coordinate
reaches the cap it already suffices. Rounding every coordinate down then
costs at most ρ in total, independently of the polynomials and level.
-/
namespace ShellAnalysis.V08
open Finset

theorem edge_mesh (n : ℕ) {ρ : ℝ} (hp : 0 < ρ) (hp' : ρ < 1) :
    ∃ s : Finset (Fin n → ℝ),
      (∀ c ∈ s, (∀ i, 0 ≤ c i) ∧ 2 - 2*ρ ≤ ∑ i, c i) ∧
      ∀ (P : Fin n → ℂ) (m : ℝ), 0 < m → (2-ρ)*m ≤ ‖∑ i, P i‖ →
        ∃ c ∈ s, ∀ i, c i*m ≤ ‖P i‖ := by
  classical
  let δ := ρ/((n:ℝ)+1)
  have hd : 0 < δ := by unfold δ; positivity
  have hbudget : (n:ℝ)*δ ≤ ρ := by
    unfold δ
    rw [← mul_div_assoc, div_le_iff₀ (by positivity)]
    linarith only [hp]
  let grid := (range (⌊(2-ρ)/δ⌋₊+1)).image fun k : ℕ => (k:ℝ)*δ
  let s := (Fintype.piFinset fun _ : Fin n => grid).filter
    fun c => (∀ i, 0 ≤ c i) ∧ 2 - 2*ρ ≤ ∑ i, c i
  refine ⟨s,fun _ h => (mem_filter.mp h).2,?_⟩
  intro P m hm hsum
  let t (i : Fin n) := min (2-ρ) (‖P i‖/m)
  have ht (i : Fin n) : 0 ≤ t i :=
    le_min (by linarith only [hp']) (by positivity)
  have htotal : 2-ρ ≤ ∑ i, t i := by
    by_cases h : ∃ i, 2-ρ ≤ ‖P i‖/m
    · obtain ⟨i,hi⟩ := h
      have he : 2-ρ = t i := (min_eq_left hi).symm
      exact he.le.trans (single_le_sum (fun j _ => ht j) (mem_univ i))
    · push Not at h
      simp only [t, min_eq_right (h _).le, ← sum_div]
      exact (le_div_iff₀ hm).mpr (hsum.trans (norm_sum_le _ _))
  let c (i : Fin n) := (⌊t i / δ⌋₊:ℝ)*δ
  have he (i : Fin n) : t i ≤ c i + δ := by
    have h := (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one (t i / δ))
    rw [add_mul, one_mul] at h
    exact h.le
  refine ⟨c,mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_,fun i => by unfold c; positivity,?_⟩,?_⟩
  · intro i
    refine mem_image.mpr ⟨⌊t i/δ⌋₊,mem_range.mpr (Nat.lt_succ_of_le ?_),rfl⟩
    exact Nat.floor_mono (div_le_div_of_nonneg_right (min_le_left _ _) hd.le)
  · have hu := htotal.trans (sum_le_sum (fun i _ => he i))
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hu
    linarith only [hu,hbudget]
  · intro i
    apply (le_div_iff₀ hm).mp
    refine le_trans ?_ (show t i ≤ ‖P i‖/m from min_le_right _ _)
    exact (le_div_iff₀ hd).mp (Nat.floor_le (div_nonneg (ht i) hd.le))

end ShellAnalysis.V08
