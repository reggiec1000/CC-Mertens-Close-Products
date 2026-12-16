import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.1. Parameters for the small conductors

For a fixed gap in the target exponent, take κa = J − 3 log J.
Then exp(κa) = H/J³ lies between a and m. This permits a constant
bound on the reciprocal prime mass and unnormalized character sums. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Filter Finset V07

def shiftKappa (a J : ℝ) : ℝ := (J - 3*log J)/a

structure ShiftScale (H J a m : ℝ) : Prop where
  large : 1000 ≤ J
  height : exp J = H
  length : m*a = H
  room : 10*J ≤ a
  positive : 0 < shiftKappa a J
  small : shiftKappa a J ≤ 1/10
  lower : a ≤ exp (shiftKappa a J*a)
  upper : exp (shiftKappa a J*a) ≤ m

theorem shift_log_cost {c : ℝ} (hc : 0 < c) :
    ∀ᶠ J : ℝ in atTop, 100*log J ≤ c*J := by
  filter_upwards [eventually_ge_atTop (1:ℝ),
    isLittleO_log_id_atTop.bound (show 0 < c/100 by positivity)] with J hJ h
  simp only [id_eq, Real.norm_of_nonneg (zero_le_one.trans hJ),
    Real.norm_of_nonneg (log_nonneg hJ)] at h
  linarith only [h]

private theorem shift_scale_aux {l u H J m : ℝ}
    (hl : 0 < l) (hh : 0 < H) (hm : 0 < m) (he : exp J = H)
    (hj : 1000 ≤ J) (hlj : 1/l ≤ J) (huj : 10*u ≤ J)
    (hg : 100*log J ≤ 1*J) (hξ : m*J^2/H ∈ Set.Icc l u) :
    ShiftScale H J (H/m) m := by
  let a := H/m
  have hJ : 0 < J := by linarith only [hj]
  have hlog := log_nonneg (show 1 ≤ J by linarith only [hj])
  have ha : 0 < a := div_pos hh hm
  have hlower := (le_div_iff₀ hh).mp hξ.1
  have hupper := (div_le_iff₀ hh).mp hξ.2
  have hroom : 10*J ≤ a := by
    apply (le_div_iff₀ hm).mpr
    apply le_of_mul_le_mul_right _ hJ
    linarith only [hupper, mul_le_mul_of_nonneg_right huj hh.le]
  have hcube : a ≤ J^3 := by
    apply (div_le_iff₀ hm).mpr
    have h := mul_le_mul_of_nonneg_right hlower (by positivity : 0 ≤ J)
    have h' := mul_le_mul_of_nonneg_right ((div_le_iff₀ hl).mp hlj) hh.le
    linarith only [h,h']
  have hk : shiftKappa a J*a = J-3*log J := div_mul_cancel₀ _ ha.ne'
  refine ⟨hj,he,mul_div_cancel₀ _ hm.ne',hroom,div_pos (by linarith only [hg,hJ]) ha,
    (div_le_iff₀ ha).mpr (by linarith only [hlog,hroom]),?_,?_⟩
  · change a ≤ exp (shiftKappa a J*a)
    rw [hk]
    refine hcube.trans ?_
    rw [← log_le_iff_le_exp (by positivity), log_pow, Nat.cast_ofNat]
    linarith only [hg,hJ]
  · change exp (shiftKappa a J*a) ≤ m
    rw [hk,exp_sub,he,show (3:ℝ)*log J = ((3:ℕ):ℝ)*log J by norm_num,
        exp_natCast_mul,exp_log hJ]
    rw [div_le_iff₀ (by positivity),mul_comm]
    exact (div_le_iff₀ hm).mp hcube

/-- A shorter primitive moment leaves room for every fixed cutoff τ < 1/2. -/
theorem shift_fraction {τ : ℝ} (ht : 0 ≤ τ) (ht' : τ < 1/2) :
    ∃ r : ℝ, 0 < r ∧ r ≤ 1/10 ∧ 2*(1+5*r)*τ ≤ 1-r := by
  let r := (1-2*τ)/20
  have hr : 0 < r := by unfold r; linarith
  refine ⟨r,hr,by unfold r; linarith,?_⟩
  have he : 20*r = 1-2*τ := by unfold r; ring
  linarith only [he,hr,mul_le_mul_of_nonneg_left ht'.le hr.le]

theorem shift_scale {K l u C r : ℝ} (hl : 0 < l) (hr : 0 < r) (hr' : r ≤ 1/10) :
    ∀ᶠ H : ℝ in atTop, ∀ m : ℝ, H^(1/3:ℝ) ≤ m → m*(log H)^2/H ∈ Set.Icc l u →
      ShiftScale H (log H) (H/m) m ∧ 2*log H ≤ r*(H/m) ∧
      (∀ p ∈ edgePool K H m, Nat.Prime p ∧ exp ((H/m)*(1-r)) ≤ (p:ℝ) ∧ (p:ℝ) ≤ exp (H/m)) ∧
      ∀ k : ℕ, |(k:ℝ)-m| ≤ C*m/log H → (1-r)*H ≤ (k:ℝ)*(H/m) ∧ (k:ℝ) ≤ 2*m := by
  filter_upwards [eventually_gt_atTop (0:ℝ), tendsto_log_atTop.eventually_ge_atTop 1000,
    tendsto_log_atTop.eventually_ge_atTop (1/l), tendsto_log_atTop.eventually_ge_atTop (10*u),
    tendsto_log_atTop.eventually_ge_atTop (3*K/r), tendsto_log_atTop.eventually_ge_atTop (C/r),
    tendsto_log_atTop.eventually_ge_atTop (2*u/r),
    tendsto_log_atTop.eventually (shift_log_cost (by norm_num : (0:ℝ) < 1))]
    with H hh hj hlj huj hk hc hu hg
  intro m hm hξ
  have hJ : 0 < log H := by linarith only [hj]
  have hm₀ := (rpow_pos_of_pos hh _).trans_le hm
  have ha := div_pos hh hm₀
  have hs := shift_scale_aux hl hh hm₀ (exp_log hh) hj hlj huj hg hξ
  refine ⟨hs,?_,?_,?_⟩
  · rw [← mul_div_assoc,le_div_iff₀ hm₀]
    apply le_of_mul_le_mul_right _ hJ
    linarith only [(div_le_iff₀ hh).mp hξ.2,
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hu) hh.le]
  · intro p hp
    obtain ⟨hpr,hlo⟩ := mem_filter.mp hp
    obtain ⟨hprime,hup⟩ := mem_primeCutoff.mp hpr
    have hlog := log_le_log (rpow_pos_of_pos hh _) hm
    rw [log_rpow hh] at hlog
    have hm' : 0 < log m := by linarith only [hJ,hlog]
    refine ⟨hprime,le_trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_left ?_ ha.le)) hlo,hup⟩
    apply sub_le_sub_left
    rw [div_le_iff₀ hm']
    linarith only [mul_le_mul_of_nonneg_left hlog hr.le,(div_le_iff₀ hr).mp hk]
  · intro k hclose
    have he : C*m/log H ≤ r*m := (div_le_iff₀ hJ).mpr
      (by linarith only [mul_le_mul_of_nonneg_right ((div_le_iff₀ hr).mp hc) hm₀.le])
    obtain ⟨h₁,h₂⟩ := abs_le.mp (hclose.trans he)
    refine ⟨?_, by linarith only [h₂,hm₀,mul_le_mul_of_nonneg_right hr' hm₀.le]⟩
    rw [← mul_div_assoc, le_div_iff₀ hm₀]
    linarith only [mul_le_mul_of_nonneg_right h₁ hh.le]

end ShellAnalysis.V08
