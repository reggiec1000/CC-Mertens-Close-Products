import ShellAnalysis.EnergyTransfer08
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Uniform parameters for Proposition 3.1

Choose the height threshold before the band scale a. Rounding v down
still leaves H/5 ≤ log X ≤ H/4 and puts a/log log X in [3/2,3].
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter

theorem eventual_critical {ε : ℝ} (he : 0 < ε) (x₀ : ℝ) :
    ∀ᶠ H : ℝ in atTop,
    let J := log H
    ∀ a : ℝ, 0 < a → |J/a - 1/2| ≤ 1/10 →
    let v := ⌊H/(4*a)⌋₊
    let X := (exp a)^v
    20 ≤ J ∧ 20*a ≤ H ∧ 4000 ≤ J*ε ∧ 1 ≤ (v:ℝ)*ε/4 ∧
    H/5 ≤ (v:ℝ)*a ∧ x₀ ≤ X ∧ 3/2 ≤ a/log (log X) ∧ a/log (log X) ≤ 3 := by
  filter_upwards [eventually_gt_atTop (0:ℝ), eventually_ge_atTop (5*x₀),
    tendsto_log_atTop.eventually_ge_atTop 24,
    tendsto_log_atTop.eventually_ge_atTop (4000/ε),
    isLittleO_log_id_atTop.bound (by norm_num : (0:ℝ) < 1/50),
    isLittleO_log_id_atTop.bound (show 0 < ε/50 by positivity)]
      with H hH hx hJ heJ hsmall hsmall'
  have hJ₀ : 0 ≤ log H := by linarith only [hJ]
  simp only [id_eq, Real.norm_of_nonneg hH.le, Real.norm_of_nonneg hJ₀] at hsmall hsmall'
  intro J a ha hk v X
  have hu : (2/5)*a ≤ J := (le_div_iff₀ ha).mp (by linarith only [(abs_le.mp hk).1])
  have hl : J ≤ (3/5)*a := (div_le_iff₀ ha).mp (by linarith only [(abs_le.mp hk).2])
  have hsize : 20*a ≤ H := by linarith only [hu,hsmall]
  have hvu : (v:ℝ)*(4*a) ≤ H :=
    (le_div_iff₀ (by positivity : 0 < 4*a)).mp (Nat.floor_le (by positivity))
  have hvl : H/5 ≤ (v:ℝ)*a := by
    have hb : H < ((v:ℝ)+1)*(4*a) :=
      (div_lt_iff₀ (by positivity : 0 < 4*a)).mp (Nat.lt_floor_add_one _)
    linarith only [hb,hsize]
  have hv : 1 ≤ (v:ℝ)*ε/4 := by
    apply le_of_mul_le_mul_right _ ha
    linarith only [hu,hsmall',mul_le_mul_of_nonneg_right hvl he.le]
  have hlog : log X = (v:ℝ)*a := by unfold X; rw [log_pow, log_exp]
  have hlow : J - 4 ≤ log (log X) := by
    have h := Real.log_le_log (by positivity : 0 < H/5) (hvl.trans_eq hlog.symm)
    rw [log_div hH.ne' (by norm_num)] at h
    linarith only [h,log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 5)]
  have hhigh : log (log X) ≤ J :=
    Real.log_le_log (by linarith only [hH,hvl,hlog]) (by linarith only [hH,hvu,hlog])
  have hpos : 0 < log (log X) := by linarith only [hlow,hJ]
  refine ⟨by linarith only [hJ], hsize, (div_le_iff₀ he).mp heJ, hv, hvl, ?_,
    (le_div_iff₀ hpos).mpr ?_, (div_le_iff₀ hpos).mpr ?_⟩
  · have hX : 0 < X := by unfold X; positivity
    linarith only [hx,hvl,hlog,log_le_sub_one_of_pos hX]
  · linarith only [hl,hhigh,ha]
  · linarith only [hu,hlow,hJ]

end ShellAnalysis.V08
