import ShellAnalysis.ShiftSplit08
import ShellAnalysis.ResidueMoment08

/-! # Paper 1, §6.1. Including the entire conductor range

When every modulus is below the cutoff the small moment includes every
character. Orthogonality bounds the count directly, without a discrepancy
estimate. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

theorem shift_all (ps : Finset ℕ) (k : ℕ) {D : Finset ℕ} {L : ℝ}
    (hd : ∀ d ∈ D, 0 < d ∧ (d:ℝ) ≤ exp L) (t : ℤ) :
    jointResidue ps D k t ≤ smallMoment ps D 1 k L := by
  refine sum_le_sum fun d hm => ?_
  obtain ⟨hd₀,hdL⟩ := hd d hm
  let _ : NeZero d := ⟨hd₀.ne'⟩
  have hall : smallChars d L = univ := by
    refine eq_univ_of_forall fun χ => mem_filter.mpr ⟨mem_univ _,?_⟩
    exact (Nat.cast_le.mpr (Nat.le_of_dvd hd₀ χ.conductor_dvd_level)).trans hdL
  rw [hall]
  simpa only [div_one, one_pow, one_mul] using
    residue_moment ps k (show (0:ℝ) < 1 from one_pos) hd₀ t

end ShellAnalysis.V08
