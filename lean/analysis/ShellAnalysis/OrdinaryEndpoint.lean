import ShellAnalysis.RoundTwo

/-!
# Endpoint using only ordinary short moments

When τ = 0 the rates coincide, and Y = √L Z. The long-moment estimate,
Lemma 2.4 and the large sieve do not occur in the argument.
-/
noncomputable section
namespace ShellAnalysis
open Real Filter Set

theorem rawRate_zero (D H m : ℝ) :
    rawRate 0 D H m = m * (log m + log (log H) - D) := by
  simp [rawRate]

theorem ordinary_levels (A K : ℝ) (ha : 0 < A) (hk : 0 < K) :
    LevelsReady 0 A K := by
  obtain ⟨D, htop⟩ := ordinary_top A K ha hk
  let D' := max D 0
  have hd : 0 ≤ D' := le_max_right _ _
  have hd' : D ≤ D' := le_max_left _ _
  refine ⟨D'+1, ?_⟩
  filter_upwards [Ordinary.eventual_params, lower_strip A K ha hk, htop] with H hq hb ho
  intro m hl hu β hβ
  have q := hq m hl hu
  have hv := q.posV
  have hm := q.posm
  rw [rawRate_zero]
  refine join_strips q (by linarith) hd ?_ (hb m hl hu β hβ)
  apply (ho m hl hu β hβ).weaken (fun _ he => he)
  exact exp_le_exp.mpr (mul_le_mul_of_nonpos_left (by linarith) (by linarith))

theorem ordinary_covers (h21 : Lemma21) :
    ∀ A : ℝ, 0 < A → ∃ D : ℝ, ∀ᶠ x : ℝ in atTop,
      ∀ T ∈ Icc (lowHeight x) (x^2), CoveredBlock A 0 D x T :=
  covered_blocks h21 0 le_rfl (by norm_num) ordinary_levels

/-- The December scale, via the first line of (4.1) alone. -/
theorem mertens_of_ordinary_estimates (rh : RiemannHypothesis) (h21 : Lemma21)
    (hcontour : ShiftedContour 0) (hlow : LowHeightBound 0) :
    ∃ B K : ℝ, 0 < B ∧ 0 < K ∧ ∀ᶠ x : ℝ in atTop,
      |mertens x| ≤ K * √x * exp (B * (√(log x) / log (log x))) := by
  simpa only [add_zero, rpow_one] using
    mertens_of_covers 0 le_rfl (by norm_num) rh hcontour hlow (ordinary_covers h21)

end ShellAnalysis
