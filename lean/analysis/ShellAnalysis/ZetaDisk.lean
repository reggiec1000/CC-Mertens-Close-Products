import ShellAnalysis.Bins
import Mathlib.Analysis.MellinTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.NumberTheory.Harmonic.ZetaAsymp
import Mathlib.NumberTheory.LSeries.Dirichlet
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Tactic.LinearCombination

/-!
# Local bounds for the pole-removed zeta function (§6)

The fractional-part representation up to `zeta_pole_removed_eq_floor_integral`
is adapted from haor, CGandGameEngineLearner/goldbach-proofs (94b5e6337),
via Visio-Vanitas/neg-moments-grh (02b57c8),
`lean/Conjectures/NegMoments/EulerMaclaurinZetaDisk.lean`, Apache-2.0.
This version uses restricted imports and only the first Euler summation
step. The subsequent estimates use it to give polynomial growth on
circles centred at 2 + it, along with a uniform lower bound at the centre.
-/

noncomputable section
namespace ShellAnalysis
namespace ZetaDisk

open Finset Filter Set MeasureTheory Complex Asymptotics
open scoped BigOperators Topology

-- Mellin representation adapted from LeventFixedAGrhProgression.
private noncomputable def fracPart (t : ℝ) : ℂ := ((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ)

private theorem measurable_fracPart : Measurable fracPart := by
  unfold fracPart
  fun_prop

private theorem frac_norm {t : ℝ} (ht : 0 ≤ t) : ‖fracPart t‖ ≤ 1 := by
  rw [fracPart, Complex.norm_of_nonneg (Nat.zero_le_self_sub_floor ht)]
  exact (Nat.self_sub_floor_lt_one t).le

private noncomputable def fracMellinFun := (Set.Ioi (1 : ℝ)).indicator fracPart

private theorem mellin_frac_eq (s : ℂ) :
    mellin fracMellinFun (-s) = ∫ t in Set.Ioi (1 : ℝ), fracPart t * (t : ℂ) ^ (-(s + 1)) := by
  have hf : (fun t : ℝ => (t : ℂ) ^ (-s - 1) • fracMellinFun t) =
      (Set.Ioi (1 : ℝ)).indicator (fun t : ℝ => fracPart t * (t : ℂ) ^ (-(s+1))) := by
    funext t
    by_cases ht : t ∈ Set.Ioi (1 : ℝ) <;>
      simp [fracMellinFun, Set.indicator, ht, smul_eq_mul, show -s-1 = -(s+1) by ring, mul_comm]
  rw [mellin, hf, setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi (by norm_num : (0:ℝ) ≤ 1))]

private theorem frac_kernel_bound (s : ℂ) {t : ℝ} (ht : 1 < t) :
    ‖fracPart t * (t : ℂ) ^ (-(s+1))‖ ≤ t ^ (-(s.re+1)) := by
  have ht' := zero_lt_one.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht', neg_re, add_re, one_re]
  exact mul_le_of_le_one_left (Real.rpow_nonneg ht'.le _) (frac_norm ht'.le)

private theorem frac_kernel_integrable (s : ℂ) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ => fracPart t * (t : ℂ) ^ (-(s+1))) (Set.Ioi 1) := by
  apply (integrableOn_Ioi_rpow_of_lt (show -(s.re+1) < -1 by linarith) zero_lt_one).mono'
  · exact (measurable_fracPart.mul (by fun_prop)).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact frac_kernel_bound s ht

private theorem zeta_mellin_right (s : ℂ) (hs : 1 < s.re) :
    riemannZeta₁ s = s - (s - 1) * s * mellin fracMellinFun (-s) := by
  have hs1 : s ≠ 1 := by intro h; simp [h] at hs
  have h0 : 0 < s.re := zero_lt_one.trans hs
  have hZ : riemannZeta s =
      s * ∫ t in Set.Ioi (1 : ℝ), (⌊t⌋₊ : ℂ) * (t : ℂ) ^ (-(s+1)) := by
    rw [← LSeries_one_eq_riemannZeta hs, LSeries_eq_mul_integral (1 : ℕ → ℂ) zero_le_one
      hs (LSeriesSummable_one_iff.mpr hs)]
    · simp [Nat.card_Icc]
    · apply Asymptotics.IsBigO.of_bound 1
      exact Eventually.of_forall (fun n => by simp [Nat.card_Icc])
  have he : (-s).re < -1 := by simpa using hs
  have hI := integral_Ioi_cpow_of_lt he zero_lt_one
  have hc : (s - 1) * (∫ t : ℝ in Set.Ioi 1, (t : ℂ) ^ (-s)) = 1 := by
    rw [hI, ofReal_one, one_cpow, show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
    field_simp [sub_ne_zero.mpr hs1]
  have hsplit : (∫ t in Set.Ioi (1:ℝ), (⌊t⌋₊ : ℂ) * (t:ℂ)^(-(s+1))) =
      (∫ t : ℝ in Set.Ioi 1, (t:ℂ)^(-s)) - mellin fracMellinFun (-s) := by
    rw [mellin_frac_eq, ← integral_sub (integrableOn_Ioi_cpow_of_lt he zero_lt_one)
      (frac_kernel_integrable s h0)]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro t ht
    have hz : (t:ℂ) ≠ 0 := ofReal_ne_zero.mpr (zero_lt_one.trans ht).ne'
    have hp : (t:ℂ) ^ (-s) = (t:ℂ) * (t:ℂ) ^ (-(s+1)) := by
      conv_lhs => rw [show -s = 1 + (-(s+1)) by ring, cpow_add _ _ hz, cpow_one]
    dsimp only
    rw [hp, fracPart, ofReal_sub, ofReal_natCast]
    ring
  have hreg : riemannZeta₁ s = (s-1) * riemannZeta s := by
    rw [riemannZeta_eq_inv_sub_mul hs1, ← mul_assoc, mul_inv_cancel₀ (sub_ne_zero.mpr hs1), one_mul]
  rw [hreg, hZ, hsplit]
  linear_combination s * hc

/-- Euler's integral representation of the zeta function after removal of its
simple pole. The entire function on the left takes the value one at one. -/
private theorem zeta_pole_removed_eq_floor_integral (s : ℂ) (hs : 0 < s.re) :
    riemannZeta₁ s = s - (s - 1) * s * ∫ t in Set.Ioi (1 : ℝ),
      (((t - (⌊t⌋₊ : ℝ) : ℝ) : ℂ) * (t : ℂ) ^ (-(s + 1))) := by
  have hbound (t : ℝ) : ‖fracMellinFun t‖ ≤ 1 := by
    by_cases ht : t ∈ Set.Ioi (1 : ℝ)
    · simpa only [fracMellinFun, Set.indicator_of_mem ht] using frac_norm (zero_lt_one.trans ht).le
    · simp [fracMellinFun, Set.indicator_of_notMem ht]
  have hloc : LocallyIntegrableOn fracMellinFun (Set.Ioi 0) := by
    apply (locallyIntegrableOn_iff isOpen_Ioi.isLocallyClosed).2
    intro K _ hK
    exact Measure.integrableOn_of_bounded hK.measure_lt_top.ne
      (measurable_fracPart.indicator measurableSet_Ioi).aestronglyMeasurable
      (Eventually.of_forall hbound)
  have htop : fracMellinFun =O[atTop] (fun t : ℝ => t ^ (-(0 : ℝ))) := by
    apply Asymptotics.IsBigO.of_bound 1
    exact Eventually.of_forall (fun t => by simpa using hbound t)
  have hbot (b : ℝ) : fracMellinFun =O[𝓝[>] 0] (fun t : ℝ => t ^ (-b)) := by
    apply Asymptotics.IsBigO.of_bound 0
    have hsm : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
      nhdsWithin_le_nhds (Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [hsm] with t ht
    simp [fracMellinFun, not_lt.mpr ht.le]
  let U := {z : ℂ | 0 < z.re}
  have ho : IsOpen U := continuous_re.isOpen_preimage (Set.Ioi (0:ℝ)) isOpen_Ioi
  have hd : AnalyticOnNhd ℂ (fun z : ℂ => z - (z - 1) * z * mellin fracMellinFun (-z)) U := by
    apply DifferentiableOn.analyticOnNhd _ ho
    intro z hz
    have hm := mellin_differentiableAt_of_isBigO_rpow (s := -z) hloc htop
      (show (-z).re < 0 by simpa using (show 0 < z.re from hz)) (hbot ((-z).re - 1)) (by linarith)
    exact (differentiableAt_id.sub (((differentiableAt_id.sub_const 1).mul differentiableAt_id).mul
      (hm.comp z differentiableAt_id.neg))).differentiableWithinAt
  have hZ := differentiable_riemannZeta₁.differentiableOn.analyticOnNhd ho
  have hagree : riemannZeta₁ =ᶠ[𝓝 (2:ℂ)] fun z => z - (z-1)*z*mellin fracMellinFun (-z) := by
    filter_upwards [(continuous_re.isOpen_preimage (Set.Ioi (1:ℝ)) isOpen_Ioi).mem_nhds
      (show 1 < (2:ℂ).re by norm_num)] with z hz
    exact zeta_mellin_right z hz
  have hh := hZ.eqOn_of_preconnected_of_eventuallyEq hd (convex_halfSpace_re_gt 0).isPreconnected
    (show (2:ℂ) ∈ U by change 0 < (2:ℂ).re; norm_num) hagree hs
  simpa only [mellin_frac_eq, fracPart] using hh

private theorem integral_bound (s : ℂ) (hs : 1/4 ≤ s.re) :
    ‖∫ t in Ioi (1 : ℝ), fracPart t * (t : ℂ) ^ (-(s + 1))‖ ≤ 4 := by
  have hlt : -(s.re+1) < -1 := by linarith
  refine (norm_integral_le_of_norm_le
    (integrableOn_Ioi_rpow_of_lt hlt zero_lt_one) ?_).trans ?_
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with t ht
    exact frac_kernel_bound s ht
  · rw [integral_Ioi_rpow_of_lt hlt zero_lt_one, Real.one_rpow,
      show -(s.re+1)+1 = -s.re by ring, neg_div_neg_eq]
    exact (div_le_iff₀ (show 0 < s.re by linarith)).mpr (by linarith)

theorem upper {t : ℝ} {s : ℂ} (hs : s ∈ Metric.closedBall (vertical 2 t) (7/4)) :
    ‖riemannZeta₁ s‖ ≤ 25 * (2+|t|)^2 := by
  have hd := Metric.mem_closedBall.mp hs
  rw [dist_eq_norm] at hd
  have hre : 1/4 ≤ s.re := by
    have hr := (Complex.abs_re_le_norm (s - vertical 2 t)).trans hd
    rw [sub_re, vertical_re, abs_le] at hr
    linarith
  have hc : ‖vertical 2 t‖ ≤ 2 + |t| := by
    unfold vertical
    simpa using norm_add_le ((2 : ℝ) : ℂ) ((t:ℂ) * I)
  have hs' : ‖s‖ ≤ 2*(2+|t|) := by
    have hh := norm_add_le (s - vertical 2 t) (vertical 2 t)
    rw [sub_add_cancel] at hh
    linarith [abs_nonneg t]
  have hs₁ : ‖s-1‖ ≤ 3*(2+|t|) := by
    have hh := norm_sub_le s 1
    rw [norm_one] at hh
    linarith [abs_nonneg t]
  rw [zeta_pole_removed_eq_floor_integral s (by linarith)]
  apply (norm_sub_le _ _).trans
  rw [norm_mul, norm_mul]
  have h := integral_bound s hre
  unfold fracPart at h
  refine (add_le_add hs' (mul_le_mul (mul_le_mul hs₁ hs' (norm_nonneg _) (by positivity))
    h (norm_nonneg _) (by positivity))).trans ?_
  nlinarith [abs_nonneg t]

open scoped LSeries.notation

theorem lower : ∃ K : ℝ, ∀ t : ℝ, 1 ≤ K * ‖riemannZeta₁ (vertical 2 t)‖ := by
  let f := ↗ArithmeticFunction.moebius
  refine ⟨∑' n, ‖LSeries.term f 2 n‖, ?_⟩
  intro t
  let s := vertical 2 t
  have hs : 1 < s.re := by simp [s]
  have hs₁ : s ≠ 1 := vertical_ne_one (by norm_num) t
  have hz : riemannZeta s * LSeries f s = 1 := by
    rw [← ArithmeticFunction.LSeries_zeta_eq_riemannZeta hs]
    exact ArithmeticFunction.LSeries_zeta_mul_Lseries_moebius hs
  have hf : Summable (LSeries.term f s) :=
    ArithmeticFunction.LSeriesSummable_moebius_iff.mpr hs
  have hL : ‖LSeries f s‖ ≤ ∑' n, ‖LSeries.term f 2 n‖ := by
    refine (norm_tsum_le_tsum_norm hf.norm).trans_eq (tsum_congr ?_)
    intro n
    simp [LSeries.norm_term_eq, s]
  have hl : 1 ≤ ‖s - 1‖ := by
    have hr := Complex.re_le_norm (s - 1)
    rw [sub_re, one_re, show s.re = 2 from vertical_re _ _] at hr
    linarith
  have hu : ‖riemannZeta s‖ ≤ ‖riemannZeta₁ s‖ := by
    rw [riemannZeta_eq_inv_sub_mul hs₁, norm_mul, norm_inv]
    exact mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hl)
  calc
    (1:ℝ) = ‖LSeries f s‖ * ‖riemannZeta s‖ := by rw [mul_comm, ← norm_mul, hz, norm_one]
    _ ≤ _ := mul_le_mul hL hu (norm_nonneg _) ((norm_nonneg _).trans hL)

end ZetaDisk

theorem zeta_disk_bounds : ∃ C : ℝ, 1 ≤ C ∧ ∀ t : ℝ,
    1 ≤ C * ‖riemannZeta₁ (vertical 2 t)‖ ∧
    ∀ z ∈ Metric.closedBall (vertical 2 t) (7/4), ‖riemannZeta₁ z‖ ≤ C * (2+|t|)^2 := by
  obtain ⟨K,hK⟩ := ZetaDisk.lower
  refine ⟨max K 25, le_trans (by norm_num : (1:ℝ) ≤ 25) (le_max_right _ _), fun t => ?_⟩
  exact ⟨(hK t).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)),
    fun _ hz => (ZetaDisk.upper hz).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))⟩

end ShellAnalysis
