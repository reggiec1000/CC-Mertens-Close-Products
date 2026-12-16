import ShellAnalysis.Vertical
import ShellAnalysis.BinCost

/-!
# Proposition 4.1 to the dyadic input of §6

The analytic inputs here are the pointwise top coverage and the two
exponential upper tails, with a single fixed error C m. The integer
endpoints, bin costs and uniformity over the height range are proved.
-/
noncomputable section
open Set MeasureTheory Filter Real
namespace ShellAnalysis

/-- Negative log of the probability bound. The upper range includes
equality at the transition. H is log T. -/
def rawRate (τ C H m : ℝ) : ℝ :=
  if m < H / (log H)^(3/2 : ℝ) then
    m * (log m + log (log H) - C)
  else
    m * (log m + (1+2*τ)*log (log H) - C)

/-- The two tails of (4.1) in Lebesgue mass and coverage at the last
level. The offset j runs from the first integer level to the last. -/
def RawTail (τ C x T : ℝ) : Prop :=
  let L := log x
  let Z := log L
  let H := log T
  let J := log H
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/J⌋₊ - m₀
  let B := levels L Z H m₀ τ
  (∀ t ∈ Icc T (2*T), zetaLog (shift τ x) t ≤ B n) ∧
  ∀ j < n, (volume.restrict (Icc T (2*T))).real {t | B j < zetaLog (shift τ x) t}
    ≤ T * exp (-rawRate τ C H ((m₀ : ℝ)+j))

theorem end_levels {H : ℝ} (hh : 1 ≤ H) (hj : 0 < log H)
    (hgap : log H ≤ H^(2/3 : ℝ)) :
    let m₀ := ⌈H^(1/3 : ℝ)⌉₊
    let n := ⌊2*H/log H⌋₊ - m₀
    1 ≤ (m₀ : ℝ) ∧ (m₀ : ℝ) ≤ 2*H^(1/3 : ℝ) ∧
    (m₀ : ℝ) + (n : ℝ) ≤ 2*H/log H := by
  have hh' := zero_lt_one.trans_le hh
  have hroot := Real.one_le_rpow hh (show 0 ≤ (1/3 : ℝ) by norm_num)
  have hstart : (⌈H^(1/3 : ℝ)⌉₊ : ℝ) ≤ 2 * H^(1/3 : ℝ) := by
    linarith [Nat.ceil_lt_add_one (show 0 ≤ H^(1/3 : ℝ) by positivity)]
  have hm : ⌈H^(1/3 : ℝ)⌉₊ ≤ ⌊2*H/log H⌋₊ := by
    refine Nat.le_floor (hstart.trans ((le_div_iff₀ hj).mpr ?_))
    rw [mul_assoc]
    have h := mul_le_mul_of_nonneg_left hgap (show 0 ≤ H^(1/3 : ℝ) by positivity)
    rw [← Real.rpow_add hh', show (1/3 : ℝ)+2/3 = 1 by norm_num, Real.rpow_one] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  refine ⟨hroot.trans (Nat.le_ceil _), hstart, ?_⟩
  rw [← Nat.cast_add, Nat.add_sub_of_le hm]
  exact Nat.floor_le (by positivity)

/-- A finite version with all size conditions displayed. -/
theorem tail_input_of_raw {τ C C' x T : ℝ}
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/4) (hc : binConstant τ C ≤ C')
    (hL : 0 < log x) (hZ : 3 ≤ log (log x))
    (hJ : log (log x)/3 ≤ log (log T))
    (hH : 1 ≤ log T) (hh : log T ≤ 3*log x)
    (hlarge : C+3 ≤ log (log (log T))) (hgap : log (log T) ≤ (log T)^(2/3 : ℝ))
    (hscale : log (log x) ≤ scale τ x)
    (hsmall : (log x)^(1/3 : ℝ) * log (log x) ≤ scale τ x)
    (hraw : RawTail τ C x T) :
    TailInput (shift τ x) T (C' * scale τ x) := by
  let H := log T
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let n := ⌊2*H/log H⌋₊ - m₀
  let rate (j : ℕ) := rawRate τ C H ((m₀ : ℝ)+j)
  obtain ⟨hm, hs, he⟩ := end_levels hH (by linarith) hgap
  have hl (j : ℕ) (_ : j < n) (h : (m₀ : ℝ)+j < H/(log H)^(3/2 : ℝ)) :
      ((m₀ : ℝ)+j) * (log ((m₀ : ℝ)+j) + log (log H) - C) ≤ rate j := by
    simp only [rate, rawRate, ite_eq_left h, le_refl]
  have hu (j : ℕ) (_ : j < n) (h : H/(log H)^(3/2 : ℝ) ≤ (m₀ : ℝ)+j) :
      ((m₀ : ℝ)+j) * (log ((m₀ : ℝ)+j) + (1+2*τ)*log (log H) - C) ≤ rate j := by
    simp only [rate, rawRate, ite_eq_right (not_lt.mpr h), le_refl]
  obtain ⟨hmono, hbase, hstep, htotal⟩ :=
    all_bin_costs (log x) (log (log x)) (log H) H m₀ τ C n rate
      hL rfl hZ hJ hH hh hτ hτ' hlarge hscale hsmall hm hs he hl hu
  exact ⟨levels (log x) (log (log x)) H m₀ τ, rate, n, levelConstant τ C * scale τ x,
    hmono, hraw.1, hraw.2, hbase, hstep,
    htotal.trans (mul_le_mul_of_nonneg_right hc (show 0 ≤ scale τ x by linarith))⟩

theorem eventually_gap :
    ∀ᶠ H : ℝ in atTop, log H ≤ H^(2/3 : ℝ) := by
  filter_upwards [(isLittleO_log_rpow_atTop (show 0 < (2/3 : ℝ) by norm_num)).eventuallyLE,
    eventually_gt_atTop (0 : ℝ)] with H hh hpos
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hpos _).le] at hh
  exact (le_abs_self _).trans hh

/-- For all sufficiently large x the size conditions hold simultaneously
on every block starting in [exp(L^(1/3)), x²]. The hypotheses here make
no assertion about the truth of the analytic tail estimate. -/
theorem eventually_tail_input (τ C C' : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/4) (hc : binConstant τ C ≤ C') :
    ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2),
      RawTail τ C x T → TailInput (shift τ x) T (C' * scale τ x) := by
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  obtain ⟨H₀, hg⟩ := eventually_atTop.mp eventually_gap
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hz.eventually_ge_atTop 3,
    hz.eventually_ge_atTop (3 * exp (C+3)), ht.eventually_ge_atTop 1,
    ht.eventually_ge_atTop H₀, eventually_loglog_le_scale τ, eventually_low_le_scale τ]
    with x hL hZ hC hlo hgap hs hsmall
  intro T hT
  have hpos : 0 < lowHeight x := exp_pos _
  have hH := Real.log_le_log hpos hT.1
  rw [lowHeight, Real.log_exp] at hH
  have hJ : log (log x)/3 ≤ log (log T) := by
    have h := Real.log_le_log (Real.rpow_pos_of_pos hL _) hH
    rw [Real.log_rpow hL] at h
    linarith
  have hh := Real.log_le_log (hpos.trans_le hT.1) hT.2
  rw [Real.log_pow, Nat.cast_ofNat] at hh
  have hlarge := (Real.le_log_iff_exp_le (show 0 < log (log T) by linarith)).mpr
    (show exp (C+3) ≤ log (log T) by linarith)
  exact tail_input_of_raw hτ hτ' hc hL hZ hJ (hlo.trans hH) (by linarith)
    hlarge (hg _ (hgap.trans hH)) hs hsmall

end ShellAnalysis
