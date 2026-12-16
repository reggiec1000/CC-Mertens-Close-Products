import ShellAnalysis.LevelBudget
import ShellAnalysis.LowerStrip
import ShellAnalysis.OrdinaryTop
import ShellAnalysis.HighTop

/-! Construct all the covers of §4 from the two named estimates. -/

noncomputable section
namespace ShellAnalysis
open Real Filter Set

theorem level_covers (h : SmoothedCharacterEstimate) (τ A K : ℝ)
    (ht : 0 < τ) (ht' : τ < 1/4) (ha : 0 < A) (hk : 0 < K) :
    LevelsReady τ A K := by
  obtain ⟨D, htop⟩ := ordinary_top A K ha hk
  let D' := max D 1
  have hd : 1 ≤ D' := le_max_right _ _
  have hd' : D ≤ D' := le_max_left _ _
  refine ⟨D'+1, ?_⟩
  filter_upwards [Ordinary.eventual_params, lower_strip A K ha hk, htop,
    high_top h τ A K ht ht' ha hk] with H hq hb ho hh
  intro m hl hu β hβ
  have q := hq m hl hu
  have hv := q.posV
  have hm := q.posm
  have low := hb m hl hu β hβ
  unfold rawRate
  split
  next =>
    refine join_strips q (by linarith) (by linarith) ?_ low
    apply (ho m hl hu β hβ).weaken (fun _ he => he)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)
  next hhi =>
    refine join_strips q (by nlinarith) (by linarith) ?_ low
    apply (hh m hl hu (le_of_not_gt hhi) β hβ).weaken (fun _ he => he)
    apply exp_le_exp.mpr
    exact mul_le_mul_of_nonpos_left (by linarith) (by linarith)

/-- The cover assumption of the first-round theorem is discharged here. -/
theorem uniform_covers (h24 : SmoothedCharacterEstimate) (h21 : Lemma21)
    (τ : ℝ) (ht : 0 < τ) (ht' : τ < 1/4) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), CoveredBlock A τ D x T :=
  covered_blocks h21 τ ht.le ht' (fun A K => level_covers h24 τ A K ht ht')

end ShellAnalysis
