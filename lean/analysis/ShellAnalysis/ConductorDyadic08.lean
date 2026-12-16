import ShellAnalysis.ConductorCover08
import Mathlib.Data.Nat.Log

/-!
# Paper 1 §4.3. Summing the conductor blocks

Include the first block [1,2) and retain exactly those blocks whose
left endpoint is at most exp(H/8). A last block can extend beyond this
cutoff because the additional conductors divide no represented modulus.
-/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07
open scoped Classical

private def block (i : ℕ) := Ico ((2:ℕ)^i) (2 * 2^i)

private theorem block_disjoint {i j : ℕ} (h : i < j) :
    Disjoint (block i) (block j) := by
  have hp : 2 * (2:ℕ)^i ≤ 2^j := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by decide) (Nat.succ_le_of_lt h)
  refine disjoint_left.mpr fun f hi hj => ?_
  exact ((mem_Ico.mp hi).2.trans_le hp).not_ge (mem_Ico.mp hj).1

private def indices (H : ℝ) : Finset ℕ :=
  (range (⌊H/4⌋₊+1)).filter fun i => log ((2^i:ℕ):ℝ) ≤ H/8

private theorem indices_size {H : ℝ} (hh : 8 ≤ H) : ((indices H).card:ℝ) ≤ H := by
  have hc : (indices H).card ≤ ⌊H/4⌋₊+1 :=
    (card_filter_le _ _).trans_eq (card_range _)
  refine (Nat.cast_le.mpr hc).trans ?_
  rw [Nat.cast_add, Nat.cast_one]
  linarith only [hh, Nat.floor_le (by linarith : 0 ≤ H/4)]

private theorem in_blocks {H : ℝ} {f : ℕ} (hf : 0 < f) (hu : (f:ℝ) ≤ exp (H/8)) :
    f ∈ (indices H).biUnion block := by
  let i := Nat.log 2 f
  have hlo : 2^i ≤ f := Nat.pow_log_le_self 2 hf.ne'
  have hhi : f < 2 * 2^i := by
    rw [← pow_succ']
    exact Nat.lt_pow_succ_log_self (by decide) f
  have hk : log ((2^i:ℕ):ℝ) ≤ H/8 := (log_le_iff_le_exp (by positivity)).mpr
    ((Nat.cast_le.mpr hlo).trans hu)
  have hi : (i:ℝ) ≤ H/4 := by
    have hl : 1/2 ≤ log 2 := by
      linarith only [one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 2)]
    rw [Nat.cast_pow, Nat.cast_ofNat, log_pow] at hk
    linarith only [hk, mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg i)]
  exact mem_biUnion.mpr ⟨i, mem_filter.mpr
    ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hi)),hk⟩, mem_Ico.mpr ⟨hlo,hhi⟩⟩

theorem dyadic_conductors {ps D : Finset ℕ} {J H B : ℝ} {u : ℕ}
    (hh : 8 ≤ H) (hb : 0 ≤ B) (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ exp (H/8))
    (hblock : ∀ F : ℕ, 0 < F → log (F:ℝ) ≤ H/8 →
      (∑ f ∈ Ico F (2*F), ∑ χ ∈ primitives f, ∑ d ∈ D,
        if h : f ∣ d then (1 / (d.totient : ℝ)) *
          ‖bandSum ps J (DirichletCharacter.changeLevel h χ)‖ ^ u else 0) ≤ B) :
    bandMoment ps D J u ≤ H * B := by
  have hs (d : ℕ) (hm : d ∈ D) (f : ℕ) (hfd : f ∣ d) :
      f ∈ (indices H).biUnion block := by
    obtain ⟨hd₀,hd'⟩ := hd d hm
    exact in_blocks (Nat.pos_of_dvd_of_pos hfd hd₀)
      ((Nat.cast_le.mpr (Nat.le_of_dvd hd₀ hfd)).trans hd')
  have hdis : Set.PairwiseDisjoint (↑(indices H) : Set ℕ) block := by
    intro i _ j _ hne
    rcases lt_or_gt_of_ne hne with h|h
    · exact block_disjoint h
    · exact (block_disjoint h).symm
  refine (conductor_cover ps D J u _ (fun d hm => (hd d hm).1) hs).trans ?_
  rw [sum_biUnion hdis]
  refine le_trans (b := ∑ _i ∈ indices H, B) ?_ ?_
  · exact sum_le_sum fun i hi => hblock (2^i) (by positivity) (mem_filter.mp hi).2
  · rw [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (indices_size hh) hb

end ShellAnalysis.V08
