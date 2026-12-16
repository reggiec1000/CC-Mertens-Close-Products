import ShellAnalysis.ShiftSplit08
import Mathlib.Data.Nat.Log

/-! # Paper 1, §6.1. The small-conductor cover

At each positive level we map only the characters below the cutoff to
their primitive conductors. The last dyadic block can cross the cutoff.
The extra terms are nonnegative and are included only in the upper bound. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07
open scoped Classical

private theorem small_fiber {d : ℕ} [NeZero d] (L : ℝ) (f : ℕ)
    (w : DirichletCharacter ℂ d → ℝ) (hw : ∀ χ, 0 ≤ w χ) :
    (∑ χ ∈ smallChars d L with χ.conductor = f, w χ) ≤
      ∑ χ ∈ primitives f, if h : f ∣ d then w (DirichletCharacter.changeLevel h χ)
        else 0 := by
  by_cases h : f ∣ d
  · have hi : ((smallChars d L).filter fun χ => χ.conductor = f) ⊆
        (primitives f).image (DirichletCharacter.changeLevel h) := by
      intro χ hχ
      have he := (mem_filter.mp hχ).2
      subst f
      exact mem_image.mpr ⟨χ.primitiveCharacter, mem_filter.mpr
        ⟨mem_univ _, χ.primitiveCharacter_isPrimitive⟩, χ.changeLevel_primitiveCharacter⟩
    refine (sum_le_sum_of_subset_of_nonneg hi (fun χ _ _ => hw χ)).trans_eq ?_
    rw [sum_image (DirichletCharacter.changeLevel_injective (R := ℂ) h).injOn]
    simp only [dite_eq_left h]
  · have hn (χ : DirichletCharacter ℂ d) : χ.conductor ≠ f :=
      fun he => h (he ▸ χ.conductor_dvd_level)
    rw [sum_filter]
    simp [h,hn]

private theorem small_group (ps D S : Finset ℕ) (J L : ℝ) (k : ℕ)
    (hd : ∀ d ∈ D, 0 < d) (hs : ∀ f : ℕ, 0 < f → (f:ℝ) ≤ exp L → f ∈ S) :
    smallMoment ps D J k L ≤ ∑ f ∈ S, ∑ χ ∈ primitives f, ∑ d ∈ D,
      if h : f ∣ d then (1/(d.totient:ℝ)) *
        ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ k else 0 := by
  let w (d : ℕ) (χ : DirichletCharacter ℂ d) :=
    (1/(d.totient:ℝ)) * ‖bandSum ps J χ‖ ^ k
  have hlevel (d : ℕ) (hm : d ∈ D) :
      (∑ χ ∈ smallChars d L, w d χ) ≤ ∑ f ∈ S, ∑ χ ∈ primitives f,
        if h : f ∣ d then w d (DirichletCharacter.changeLevel h χ) else 0 := by
    let _ : NeZero d := ⟨(hd d hm).ne'⟩
    have hf : ∀ χ ∈ smallChars d L, χ.conductor ∈ S := fun χ hχ =>
      hs _ (Nat.pos_of_dvd_of_pos χ.conductor_dvd_level (hd d hm)) (mem_filter.mp hχ).2
    rw [← sum_fiberwise_of_maps_to (g := fun χ : DirichletCharacter ℂ d => χ.conductor) hf]
    exact sum_le_sum fun f _ => small_fiber L f (w d) (by intro; unfold w; positivity)
  unfold smallMoment
  simp only [mul_sum]
  refine (sum_le_sum hlevel).trans_eq ?_
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem small_cover {ps D : Finset ℕ} {J H L A : ℝ} {k : ℕ}
    (hh : 0 ≤ H) (hl : L ≤ H) (ha : 0 ≤ A) (hd : ∀ d ∈ D, 0 < d)
    (hblock : ∀ F : ℕ, 0 < F → log (F:ℝ) ≤ L →
      (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ∑ d ∈ D,
        if h : f ∣ d then (1 / (d.totient : ℝ)) *
          ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ k else 0) ≤ A) :
    smallMoment ps D J k L ≤ (2*H+2)*A := by
  let indices := (range (⌊2*H⌋₊+1)).filter fun i => log ((2^i:ℕ):ℝ) ≤ L
  let block (i : ℕ) := Ico ((2:ℕ)^i) (2*2^i)
  have hi (f : ℕ) (hf : 0 < f) (hfl : (f:ℝ) ≤ exp L) :
      f ∈ indices.biUnion block := by
    let i := Nat.log 2 f
    have hlo : 2^i ≤ f := Nat.pow_log_le_self 2 hf.ne'
    have hhi : f < 2 * 2^i := by
      rw [← pow_succ']
      exact Nat.lt_pow_succ_log_self (by decide) f
    have hk : log ((2^i:ℕ):ℝ) ≤ L := (log_le_iff_le_exp (by positivity)).mpr
      ((Nat.cast_le.mpr hlo).trans hfl)
    have hb : (i:ℝ) ≤ 2*H := by
      have hlog : 1/2 ≤ log 2 := by
        linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hk
      linarith only [hl, hk, mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg i)]
    exact mem_biUnion.mpr ⟨i, mem_filter.mpr
      ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hb)),hk⟩, mem_Ico.mpr ⟨hlo,hhi⟩⟩
  have hdis : Set.PairwiseDisjoint (↑indices : Set ℕ) block := by
    have dis (i j : ℕ) (h : i < j) : Disjoint (block i) (block j) := by
      have hp : 2 * (2:ℕ)^i ≤ 2^j := by
        rw [← pow_succ']
        exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
      exact disjoint_left.mpr fun _ h₁ h₂ =>
        ((mem_Ico.mp h₁).2.trans_le hp).not_ge (mem_Ico.mp h₂).1
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact dis i j h
    · exact (dis j i h).symm
  refine (small_group ps D _ J L k hd hi).trans ?_
  rw [sum_biUnion hdis]
  refine le_trans (b := ∑ _i ∈ indices, A) ?_ ?_
  · exact sum_le_sum fun i hm => hblock (2^i) (by positivity) (mem_filter.mp hm).2
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ ha
    have hc : indices.card ≤ ⌊2*H⌋₊+1 := (card_filter_le _ _).trans_eq (card_range _)
    refine (Nat.cast_le.mpr hc).trans ?_
    rw [Nat.cast_add, Nat.cast_one]
    linarith only [Nat.floor_le (by positivity : 0 ≤ 2*H)]

end ShellAnalysis.V08
