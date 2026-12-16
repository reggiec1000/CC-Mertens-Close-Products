import ShellAnalysis.JointResidues08

/-! # Paper 1, §6.2. Absorbing the prime mass and signed offsets

For J = log H, the harmonic bound gives 1 + mass ≤ J². Even with
2m factors, the logarithmic cost, including normalization and the two
signs, is at most 9m log J for fixed M and sufficiently large H.
-/
namespace ShellAnalysis.V08
open Real Filter Finset

private theorem joint_absorb_scalar {S M J m η σ : ℝ} {r : ℕ}
    (hS : 0 < S) (hS' : S ≤ J^2) (hM : 0 < M) (hM' : M ≤ J)
    (hJ : 2 ≤ J) (hm : 1 ≤ m) (hr : (r:ℝ) ≤ 2*m)
    (hgap : 9*log J ≤ (σ-η)*J) :
    S^r * (2*exp (η*m*J) * exp (-(σ*m*J))) ≤ (1/(M*J))^r := by
  have hJ₁ : 1 ≤ J := by linarith only [hJ]
  have hj := zero_lt_one.trans_le hJ₁
  have hl := log_le_log hS hS'
  rw [log_pow, Nat.cast_ofNat] at hl
  have hmass : log S + log M + log J ≤ 4*log J := by
    linarith only [hl,log_le_log hM hM']
  have htwo := (log_le_log (by norm_num : (0:ℝ) < 2) hJ).trans
    (le_mul_of_one_le_left (log_nonneg hJ₁) hm)
  rw [← log_le_log_iff (by positivity) (by positivity),
    log_mul (by positivity) (by positivity), log_pow,
    log_mul (by positivity) (exp_pos _).ne', log_mul (by norm_num) (exp_pos _).ne',
    log_exp, log_exp, log_pow, log_div one_ne_zero (by positivity), log_one,
    log_mul hM.ne' hj.ne']
  linarith only [htwo, mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg r),
    mul_le_mul_of_nonneg_right hr (log_nonneg hJ₁),
    mul_le_mul_of_nonneg_left hgap (zero_le_one.trans hm)]

theorem joint_absorb {K η σ M : ℝ} (hσ : η < σ) (hM : 0 < M) :
    ∀ᶠ H : ℝ in atTop, ∀ (m : ℝ) (r : ℕ), H^(1/3:ℝ) ≤ m → m ≤ H → (r:ℝ) ≤ 2*m →
      (1 + ∑ p ∈ edgePool K H m, 1/(p:ℝ))^r *
        (2*exp (η*m*log H) * exp (-(σ*m*log H))) ≤ (1/(M*log H))^r := by
  obtain ⟨C,hC,harm⟩ := prime_harmonic
  have hgap : ∀ᶠ J : ℝ in atTop, 9*log J ≤ (σ-η)*J := by
    filter_upwards [eventually_ge_atTop (1:ℝ),
      isLittleO_log_id_atTop.bound (show 0 < (σ-η)/9 from div_pos (sub_pos.mpr hσ) (by norm_num))]
      with J hJ hsmall
    simp only [id_eq, Real.norm_of_nonneg (zero_le_one.trans hJ),
      Real.norm_of_nonneg (log_nonneg hJ)] at hsmall
    linarith only [hsmall]
  filter_upwards [eventually_ge_atTop (1:ℝ), tendsto_log_atTop.eventually_ge_atTop 2,
    tendsto_log_atTop.eventually_ge_atTop M, tendsto_log_atTop.eventually_ge_atTop (1+2*C),
    tendsto_log_atTop.eventually hgap] with H hH hJ hM' hC' hg
  intro m r hl hu hr
  have hm := (one_le_rpow hH (show 0 ≤ (1/3:ℝ) by norm_num)).trans hl
  have hm₀ := zero_lt_one.trans_le hm
  have ha := (one_le_div hm₀).mpr hu
  have hJ₁ : 1 ≤ log H := by linarith only [hJ]
  have hmass := (harm (H/m) ha).trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (log_le_log (zero_lt_one.trans_le ha)
      (div_le_self (zero_le_one.trans hH) hm))) hC.le)
  have hsub : (∑ p ∈ edgePool K H m, 1/(p:ℝ)) ≤
      ∑ p ∈ primeCutoff (H/m), 1/(p:ℝ) :=
    sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
  refine joint_absorb_scalar (by positivity) ?_ hM hM' hJ hm hr hg
  linarith only [hsub,hmass,hJ₁,mul_le_mul_of_nonneg_left hJ₁ hC.le,
    mul_le_mul_of_nonneg_right hC' (zero_le_one.trans hJ₁)]

end ShellAnalysis.V08
