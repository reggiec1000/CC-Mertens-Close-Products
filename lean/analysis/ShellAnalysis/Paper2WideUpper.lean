import ShellAnalysis.Paper2WideEuler
import ShellAnalysis.Paper2Rankin

/-! # Paper 2, Lemma 2.4. Uniform smooth counts on every compact range

Choose the shift δ with 0 < δ ≤ 1/u. This keeps the Rankin exponent
between δ and 1. The factor log P from the Euler product fits into
any fixed multiple of P^δ uniformly, since P ≥ log X. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter V08 ShellAnalysis.CloseProducts

theorem smooth_euler_wide {l u ε : ℝ} (hl : 1 < l) (hlu : l ≤ u) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ ε ∧ ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P →
      l ≤ log P / log (log X) → log P / log (log X) ≤ u →
      Shell.Rankin.euler (Nat.primesLE ⌊P⌋₊).toList (rank (1-log (log X)/log P + δ)) ≤
        X^ε := by
  have hu := (zero_lt_one.trans hl).trans_le hlu
  let δ := min ε (1/u)
  have hd : 0 < δ := by unfold δ; positivity
  have hdu : δ ≤ 1/u := min_le_right _ _
  obtain ⟨C,hC,hcost⟩ := euler_bound_wide hd
  have hsmall := ((isLittleO_log_rpow_atTop hd).const_mul_left C).bound he
  obtain ⟨P₀,hP₀⟩ := eventually_atTop.mp hsmall
  refine ⟨δ,hd,min_le_left _ _,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop P₀] with X hx hX hb
  intro P hp hlo hhi
  have hp₀ := zero_lt_one.trans hp
  have hX₀ := zero_lt_one.trans hX
  have hll := log_pos hX
  have hpl := log_pos hp
  have hle : log (log X) ≤ log P :=
    (one_le_div hll).mp (hl.le.trans hlo)
  have hP := (log_le_log_iff hX₀ hp₀).mp hle
  have hδ : δ ≤ log (log X)/log P := by
    refine hdu.trans ?_
    rw [div_le_div_iff₀ hu hpl]
    linarith only [(div_le_iff₀ hll).mp hhi]
  let α := 1-log (log X)/log P
  have ha : 0 ≤ α := sub_nonneg.mpr ((div_le_one hpl).mpr hle)
  have ha' : α+δ ≤ 1 := by unfold α; linarith only [hδ]
  have hpow : P^(1-(α+δ)) = log X / P^δ := by
    rw [show 1-(α+δ) = log (log X)/log P - δ by unfold α; ring,
      rpow_sub hp₀,rpow_def_of_pos hp₀,mul_div_cancel₀ _ hpl.ne',exp_log hX₀]
  have hb' := hP₀ P (hb.trans hP)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hp₀ _).le] at hb'
  have hlog : C*log P ≤ ε*P^δ := (le_abs_self _).trans hb'
  refine (hcost (α+δ) P (le_add_of_nonneg_left ha) ha' hp).trans ?_
  rw [rpow_def_of_pos hx,exp_le_exp,hpow,← mul_div_assoc,div_le_iff₀ (by positivity : 0 < P^δ)]
  linarith only [mul_le_mul_of_nonneg_right hlog hX₀.le]

theorem smooth_upper_wide {l u ε : ℝ} (hl : 1 < l) (hlu : l ≤ u) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ P : ℝ, 1 < P → l ≤ log P / log (log X) →
      log P / log (log X) ≤ u → ∀ U : ℝ, 1 ≤ U → U ≤ X →
        (psi U P : ℝ) ≤ U^(1-log (log X)/log P) * X^ε := by
  obtain ⟨δ,hd,hd',hbound⟩ := smooth_euler_wide hl hlu (half_pos he)
  filter_upwards [eventually_ge_atTop (1:ℝ),tendsto_log_atTop.eventually_gt_atTop 1,
    hbound] with X hx hX hcost
  intro P hp hlo hhi U hu hux
  have hx₀ := zero_lt_one.trans_le hx
  have hu₀ := zero_lt_one.trans_le hu
  have hle : log (log X) ≤ log P :=
    (one_le_div (log_pos hX)).mp (hl.le.trans hlo)
  let α := 1-log (log X)/log P
  have ha : 0 ≤ α := sub_nonneg.mpr ((div_le_one (log_pos hp)).mpr hle)
  calc
    (psi U P : ℝ) ≤ _ := psi_rankin (s := α+δ) (add_pos_of_nonneg_of_pos ha hd) hp.le hu
    _ ≤ U^(α+δ) * X^(ε/2) :=
      mul_le_mul_of_nonneg_left (hcost P hp hlo hhi) (by positivity)
    _ ≤ U^α * X^ε := by
      rw [rpow_add hu₀,mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      calc
        _ ≤ X^δ * X^(ε/2) := mul_le_mul_of_nonneg_right
          (rpow_le_rpow hu₀.le hux hd.le) (by positivity)
        _ ≤ X^ε := by
          rw [← rpow_add hx₀]
          exact rpow_le_rpow_of_exponent_le hx (by linarith only [hd'])

end ShellAnalysis.Paper2
