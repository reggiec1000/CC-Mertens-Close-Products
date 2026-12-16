import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic.LinearCombination

/-!
# Truncated Perron kernel away from the discontinuity (§6)

Adapted from the elementary integral bounds by caciniep in
CGandGameEngineLearner/goldbach-proofs (083a74eed), via
Visio-Vanitas/neg-moments-grh (02b57c8), Apache-2.0,
lean/Conjectures/NegMoments/TruncatedPerronMobiusR.lean, §§2–3.
See the accompanying licence and attribution notices.

This version uses a smaller set of imports, omits the small-frequency
estimate, and combines both half-lines into a single bound over Icc.
-/

namespace ShellAnalysis
open MeasureTheory Filter Topology

private noncomputable def perronInt (c H u : ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ t in (-H)..H, Complex.exp (((c : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
      ((c : ℂ) + (t : ℂ) * Complex.I)

private lemma hasDerivAt_inv_vert {a : ℝ} (ha : a ≠ 0) (t : ℝ) :
    HasDerivAt
      (fun y : ℝ => ((Real.arctan (y / a) : ℝ) : ℂ) -
        (Complex.I / 2) * ((Real.log (a ^ 2 + y ^ 2) : ℝ) : ℂ))
      (1 / ((a : ℂ) + (t : ℂ) * Complex.I)) t := by
  have hden_pos : 0 < a ^ 2 + t ^ 2 := by positivity
  have hd1 : HasDerivAt (fun y : ℝ => Real.arctan (y / a)) (a / (a ^ 2 + t ^ 2)) t := by
    have hlin : HasDerivAt (fun y : ℝ => y / a) (1 / a) t := by
      simpa using (hasDerivAt_id t).div_const a
    have hcomp := (Real.hasDerivAt_arctan (t / a)).comp t hlin
    change HasDerivAt (fun y : ℝ => Real.arctan (y / a)) _ t at hcomp
    exact hcomp.congr_deriv (by field_simp [ha, hden_pos.ne'])
  have hd2 : HasDerivAt (fun y : ℝ => Real.log (a ^ 2 + y ^ 2)) ((2 * t) / (a ^ 2 + t ^ 2)) t := by
    have hinner : HasDerivAt (fun y : ℝ => a ^ 2 + y ^ 2) (2 * t) t := by
      have h := (hasDerivAt_const t (a ^ 2)).add (hasDerivAt_pow 2 t)
      exact h.congr_deriv (by ring)
    exact hinner.log hden_pos.ne'
  have hc1 := hd1.ofReal_comp
  have hc2 := (hd2.ofReal_comp).const_mul (Complex.I / 2)
  refine (hc1.sub hc2).congr_deriv ?_
  have hcne : ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hden_c_ne : ((a ^ 2 + t ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hden_eq : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 = ((a ^ 2 + t ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : (a : ℂ) ^ 2 + (t : ℂ) ^ 2 ≠ 0 := hden_eq ▸ hden_c_ne
  push_cast
  field_simp [hcne, hden_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma hasDerivAt_inv_horiz {y : ℝ} (hy : y ≠ 0) (x : ℝ) :
    HasDerivAt
      (fun s : ℝ => (1 / 2 : ℂ) * ((Real.log (s ^ 2 + y ^ 2) : ℝ) : ℂ) -
        Complex.I * ((Real.arctan (s / y) : ℝ) : ℂ))
      (1 / ((x : ℂ) + (y : ℂ) * Complex.I)) x := by
  have hden_pos : 0 < x ^ 2 + y ^ 2 := by positivity
  have hd1 : HasDerivAt (fun s : ℝ => Real.log (s ^ 2 + y ^ 2)) ((2 * x) / (x ^ 2 + y ^ 2)) x := by
    have hinner : HasDerivAt (fun s : ℝ => s ^ 2 + y ^ 2) (2 * x) x := by
      have h := (hasDerivAt_pow 2 x).add (hasDerivAt_const x (y ^ 2))
      exact h.congr_deriv (by ring)
    exact hinner.log hden_pos.ne'
  have hd2 : HasDerivAt (fun s : ℝ => Real.arctan (s / y)) (y / (x ^ 2 + y ^ 2)) x := by
    have hlin : HasDerivAt (fun s : ℝ => s / y) (1 / y) x := by
      simpa using (hasDerivAt_id x).div_const y
    have hcomp := (Real.hasDerivAt_arctan (x / y)).comp x hlin
    change HasDerivAt (fun s : ℝ => Real.arctan (s / y)) _ x at hcomp
    exact hcomp.congr_deriv (by field_simp [hy, hden_pos.ne']; ring)
  have hc1 := (hd1.ofReal_comp).const_mul (1 / 2 : ℂ)
  have hc2 := (hd2.ofReal_comp).const_mul Complex.I
  refine (hc1.sub hc2).congr_deriv ?_
  have hcne : ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hden_c_ne : ((x ^ 2 + y ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hden_pos.ne'
  have hden_eq : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 = ((x ^ 2 + y ^ 2 : ℝ) : ℂ) := by push_cast; ring
  have hden_ne : (x : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := hden_eq ▸ hden_c_ne
  push_cast
  field_simp [hcne, hden_ne]
  ring_nf
  rw [Complex.I_sq]
  ring

private lemma cont_inv_vert {a : ℝ} (ha : a ≠ 0) :
    Continuous (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hlin : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hinv : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  simpa only [one_div] using hinv

private lemma cont_inv_horiz {y : ℝ} (hy : y ≠ 0) :
    Continuous (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro x h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hinv : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  simpa only [one_div] using hinv

private lemma cont_exp_div_vert {a : ℝ} (ha : a ≠ 0) (u : ℝ) :
    Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) /
      ((a : ℂ) + (t : ℂ) * Complex.I)) := by
  have hne : ∀ t : ℝ, ((a : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
    intro t h0; have hre := congrArg Complex.re h0; simp at hre; exact ha hre
  have hlin : Continuous (fun t : ℝ => (a : ℂ) + (t : ℂ) * Complex.I) :=
    continuous_const.add (Complex.continuous_ofReal.mul continuous_const)
  have hexp : Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ))) :=
    Complex.continuous_exp.comp (hlin.mul continuous_const)
  have hinv : Continuous (fun t : ℝ => ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  have hmul : Continuous (fun t : ℝ => Complex.exp (((a : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)) *
      ((a : ℂ) + (t : ℂ) * Complex.I)⁻¹) := hexp.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma cont_exp_div_horiz {y : ℝ} (hy : y ≠ 0) (u : ℝ) :
    Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) /
      ((x : ℂ) + (y : ℂ) * Complex.I)) := by
  have hne : ∀ x : ℝ, ((x : ℂ) + (y : ℂ) * Complex.I) ≠ 0 := by
    intro x h0; have him := congrArg Complex.im h0; simp at him; exact hy him
  have hlin : Continuous (fun x : ℝ => (x : ℂ) + (y : ℂ) * Complex.I) :=
    Complex.continuous_ofReal.add continuous_const
  have hexp : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ))) :=
    Complex.continuous_exp.comp (hlin.mul continuous_const)
  have hinv : Continuous (fun x : ℝ => ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hlin.inv₀ hne
  have hmul : Continuous (fun x : ℝ => Complex.exp (((x : ℂ) + (y : ℂ) * Complex.I) * (u : ℂ)) *
      ((x : ℂ) + (y : ℂ) * Complex.I)⁻¹) := hexp.mul hinv
  simpa only [div_eq_mul_inv] using hmul

private lemma integral_inv_vert {a H : ℝ} (ha : a ≠ 0) :
    (∫ t in (-H)..H, (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) =
      ((2 * Real.arctan (H / a) : ℝ) : ℂ) := by
  have hint : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((a : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
    (cont_inv_vert ha).intervalIntegrable (-H) H
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hasDerivAt_inv_vert ha t) hint]
  simp only [neg_div, Real.arctan_neg, neg_sq, Complex.ofReal_neg]
  push_cast
  ring

private lemma integral_inv_horiz_diff {R c H : ℝ} (hH : H ≠ 0) :
    (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) =
      Complex.I * ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) := by
  have hint1 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
    (cont_inv_horiz (neg_ne_zero.mpr hH)).intervalIntegrable (-R) c
  have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
    (cont_inv_horiz hH).intervalIntegrable (-R) c
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_horiz (neg_ne_zero.mpr hH) x) hint1,
    intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hasDerivAt_inv_horiz hH x) hint2]
  simp only [neg_sq, div_neg, neg_div, Real.arctan_neg, neg_neg, Complex.ofReal_neg]
  push_cast
  ring

private lemma boundary_rect_inv_eq {R c H : ℝ} (hR : 0 < R) (hc : 0 < c) (hH : 0 < H) :
    (((∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
        ∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) +
      Complex.I • ∫ t in (-H)..H, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) -
    Complex.I • ∫ t in (-H)..H, (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) =
    2 * (Real.pi : ℂ) * Complex.I := by
  rw [integral_inv_horiz_diff hH.ne', integral_inv_vert hc.ne', integral_inv_vert (neg_ne_zero.mpr hR.ne')]
  simp only [smul_eq_mul, div_neg, Real.arctan_neg]
  have h1 : Real.arctan (c / H) + Real.arctan (H / c) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hc hH)
    rw [inv_div] at this
    linarith
  have h2 : Real.arctan (R / H) + Real.arctan (H / R) = Real.pi / 2 := by
    have := Real.arctan_inv_of_pos (div_pos hR hH)
    rw [inv_div] at this
    linarith
  have hsum :
      ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
        ((2 * Real.arctan (H / c) : ℝ) : ℂ) -
        ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ) =
      2 * (Real.pi : ℂ) := by
    rw [← Complex.ofReal_add, ← Complex.ofReal_sub]
    have hr : 2 * (Real.arctan (c / H) + Real.arctan (R / H)) + 2 * Real.arctan (H / c) -
        2 * (-Real.arctan (H / R)) = 2 * Real.pi := by linarith
    rw [hr]
    push_cast
    ring
  calc
    Complex.I * ((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
        Complex.I * ((2 * Real.arctan (H / c) : ℝ) : ℂ) -
        Complex.I * ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ)
        = Complex.I * (((2 * (Real.arctan (c / H) + Real.arctan (R / H)) : ℝ) : ℂ) +
            ((2 * Real.arctan (H / c) : ℝ) : ℂ) - ((2 * (-Real.arctan (H / R)) : ℝ) : ℂ)) := by ring
    _ = Complex.I * (2 * (Real.pi : ℂ)) := by rw [hsum]
    _ = 2 * (Real.pi : ℂ) * Complex.I := by ring

private lemma integral_exp_div_eq {a b H u : ℝ} (hH : 0 < H) (hu : u ≠ 0) :
    (∫ x in a..b, Real.exp (x * u) / H) = (Real.exp (b * u) - Real.exp (a * u)) / (H * u) := by
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hderiv : ∀ x ∈ Set.uIcc a b,
      HasDerivAt (fun s : ℝ => Real.exp (s * u) / (H * u)) (Real.exp (x * u) / H) x := by
    intro x _
    have hlin : HasDerivAt (fun s : ℝ => s * u) u x := by simpa using (hasDerivAt_id x).mul_const u
    have hd := (hlin.exp).div_const (H * u)
    exact hd.congr_deriv (by field_simp [hH.ne', hu])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_exp]
  ring

private lemma norm_horiz_exp_int_le {a b H u : ℝ} (hab : a ≤ b) (hH : 0 < H) (hu : u ≠ 0) :
    ‖∫ x in a..b, Complex.exp (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + (H : ℂ) * Complex.I)‖ ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
  have hpt : ∀ x ∈ Set.Ioc a b,
      ‖Complex.exp (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)) / ((x : ℂ) + (H : ℂ) * Complex.I)‖ ≤
        Real.exp (x * u) / H := by
    intro x _
    rw [norm_div, Complex.norm_exp]
    have hre : (((x : ℂ) + (H : ℂ) * Complex.I) * (u : ℂ)).re = x * u := by simp
    rw [hre]
    have hden : H ≤ ‖(x : ℂ) + (H : ℂ) * Complex.I‖ := by
      have him : ((x : ℂ) + (H : ℂ) * Complex.I).im = H := by simp
      calc
        H = |((x : ℂ) + (H : ℂ) * Complex.I).im| := by rw [him, abs_of_pos hH]
        _ ≤ ‖(x : ℂ) + (H : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hH hden
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hnb := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt) hint_exp
  rw [integral_exp_div_eq hH hu] at hnb
  have hle_abs : (Real.exp (b * u) - Real.exp (a * u)) / (H * u) ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
    calc
      (Real.exp (b * u) - Real.exp (a * u)) / (H * u)
          ≤ |(Real.exp (b * u) - Real.exp (a * u)) / (H * u)| := le_abs_self _
      _ = |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
            rw [abs_div, abs_mul, abs_of_pos hH]
  exact le_trans hnb hle_abs

private lemma norm_horiz_exp_int_neg_le {a b H u : ℝ} (hab : a ≤ b) (hH : 0 < H) (hu : u ≠ 0) :
    ‖∫ x in a..b, Complex.exp (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
        ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)‖ ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
  have hpt : ∀ x ∈ Set.Ioc a b,
      ‖Complex.exp (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)) /
          ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)‖ ≤
        Real.exp (x * u) / H := by
    intro x _
    rw [norm_div, Complex.norm_exp]
    have hre : (((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) * (u : ℂ)).re = x * u := by simp
    rw [hre]
    have hden : H ≤ ‖(x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I‖ := by
      have him : ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im = -H := by simp
      calc
        H = |((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im| := by rw [him, abs_neg, abs_of_pos hH]
        _ ≤ ‖(x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I‖ := Complex.abs_im_le_norm _
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hH hden
  have hint_exp : IntervalIntegrable (fun x : ℝ => Real.exp (x * u) / H) volume a b :=
    ((Real.continuous_exp.comp (continuous_id.mul continuous_const)).div_const H).intervalIntegrable a b
  have hnb := intervalIntegral.norm_integral_le_of_norm_le hab (Filter.Eventually.of_forall hpt) hint_exp
  rw [integral_exp_div_eq hH hu] at hnb
  have hle_abs : (Real.exp (b * u) - Real.exp (a * u)) / (H * u) ≤
      |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
    calc
      (Real.exp (b * u) - Real.exp (a * u)) / (H * u)
          ≤ |(Real.exp (b * u) - Real.exp (a * u)) / (H * u)| := le_abs_self _
      _ = |Real.exp (b * u) - Real.exp (a * u)| / (H * |u|) := by
            rw [abs_div, abs_mul, abs_of_pos hH]
  exact le_trans hnb hle_abs

set_option maxHeartbeats 1600000 in
private lemma perronInt_neg_bound {c H u : ℝ} (hc : 0 < c) (hH : 0 < H) (hu : u < 0) :
    ‖perronInt c H u‖ ≤ Real.exp (c * u) / (Real.pi * H * |u|) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set R : ℝ := max (c + 1) (H / (Real.pi * ε) + 1)
  have hRc : c < R := lt_of_lt_of_le (by linarith) (le_max_left _ _)
  have hR_pos : 0 < R := lt_trans hc hRc
  let f : ℂ → ℂ := fun s => Complex.exp (s * (u : ℂ)) / s
  have hdiff : DifferentiableOn ℂ f
      (Set.uIcc ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).re ((R : ℂ) + (H : ℂ) * Complex.I).re ×ℂ
        Set.uIcc ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I).im ((R : ℂ) + (H : ℂ) * Complex.I).im) := by
    intro s hs
    have hs_re : c ≤ s.re := by
      have h1 := hs.1
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
        Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero, Set.uIcc_of_le hRc.le] at h1
      exact h1.1
    have hs_ne : s ≠ 0 := by intro h0; rw [h0] at hs_re; simp at hs_re; linarith
    exact ((differentiableAt_id.mul_const (u : ℂ)).cexp.div differentiableAt_id hs_ne).differentiableWithinAt
  have hrect := Complex.integral_boundary_rect_eq_zero_of_differentiableOn f
    ((c : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((R : ℂ) + (H : ℂ) * Complex.I) hdiff
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hrect
  set IC : ℂ := ∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)
  set IR : ℂ := ∫ t in (-H)..H, f ((R : ℂ) + (t : ℂ) * Complex.I)
  set IB : ℂ := ∫ x in c..R, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)
  set IT : ℂ := ∫ x in c..R, f ((x : ℂ) + (H : ℂ) * Complex.I)
  have hEq :
      perronInt c H u =
        (1 / (2 * Real.pi : ℂ)) * IR +
        (1 / (2 * Real.pi * Complex.I)) * IB -
        (1 / (2 * Real.pi * Complex.I)) * IT := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsolve : Complex.I * IC = Complex.I * IR + IB - IT := by linear_combination -hrect
    have hper : perronInt c H u = (1 / (2 * Real.pi : ℂ)) * IC := rfl
    rw [hper]
    field_simp [hI, hpi]
    linear_combination hsolve
  have hvert_norm : ‖(1 / (2 * Real.pi : ℂ)) * IR‖ ≤ ε := by
    rw [norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcoef]
    have hpt : ∀ t ∈ Set.uIoc (-H) H, ‖f ((R : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / R := by
      intro t _
      simp only [f, norm_div, Complex.norm_exp]
      have hre : (((R : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = R * u := by simp
      rw [hre]
      have hexp : Real.exp (R * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : R ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hre2 : ((R : ℂ) + (t : ℂ) * Complex.I).re = R := by simp
        calc
          R = |((R : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre2, abs_of_pos hR_pos]
          _ ≤ ‖(R : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      exact div_le_div₀ zero_le_one hexp hR_pos hden
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_le
    have h1 : 1 / (2 * Real.pi) * ‖IR‖ ≤ H / (Real.pi * R) := by
      have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hrew : 1 / (2 * Real.pi) * (1 / R * (2 * H)) = H / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hR_pos.ne']
      linarith
    have hR_big : H / (Real.pi * ε) ≤ R := le_trans (by linarith) (le_max_right _ _)
    have h2 : H / (Real.pi * R) ≤ ε := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hR_pos)]
      have := (div_le_iff₀ (mul_pos Real.pi_pos hε)).mp hR_big
      linarith
    linarith
  have hcoef_I : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_diff : |Real.exp (R * u) - Real.exp (c * u)| ≤ Real.exp (c * u) := by
    have hle : Real.exp (R * u) ≤ Real.exp (c * u) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonpos (by linarith)]
    linarith [Real.exp_pos (R * u)]
  have hhor1 : ‖(1 / (2 * Real.pi * Complex.I)) * IB‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_neg_le hRc.le hH hu.ne
    have h2 : |Real.exp (R * u) - Real.exp (c * u)| / (H * |u|) ≤ Real.exp (c * u) / (H * |u|) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * |u|)) = Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
      ring
    linarith
  have hhor2 : ‖(1 / (2 * Real.pi * Complex.I)) * IT‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_le hRc.le hH hu.ne
    have h2 : |Real.exp (R * u) - Real.exp (c * u)| / (H * |u|) ≤ Real.exp (c * u) / (H * |u|) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le (abs_nonneg u))
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * |u|)) = Real.exp (c * u) / (2 * Real.pi * H * |u|) := by
      ring
    linarith
  rw [hEq]
  have htri1 := norm_sub_le ((1 / (2 * Real.pi : ℂ)) * IR + (1 / (2 * Real.pi * Complex.I)) * IB)
    ((1 / (2 * Real.pi * Complex.I)) * IT)
  have htri2 := norm_add_le ((1 / (2 * Real.pi : ℂ)) * IR) ((1 / (2 * Real.pi * Complex.I)) * IB)
  have hsum_eq : Real.exp (c * u) / (2 * Real.pi * H * |u|) + Real.exp (c * u) / (2 * Real.pi * H * |u|) =
      Real.exp (c * u) / (Real.pi * H * |u|) := by ring
  linarith

set_option maxHeartbeats 1600000 in
private lemma perronInt_pos_bound {c H u : ℝ} (hc : 0 < c) (hH : 0 < H) (hu : 0 < u) :
    ‖perronInt c H u - 1‖ ≤ Real.exp (c * u) / (Real.pi * H * u) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  set R : ℝ := max 1 (H / (Real.pi * ε) + 1)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let g : ℂ → ℂ := fun s => if s = 0 then (u : ℂ) else (Complex.exp (s * (u : ℂ)) - 1) / s
  have hg_cont : Continuous g := by
    rw [continuous_iff_continuousAt]
    intro s
    by_cases hs : s = 0
    · subst hs
      rw [continuousAt_iff_punctured_nhds]
      have hderiv : HasDerivAt (fun z : ℂ => Complex.exp (z * (u : ℂ))) (u : ℂ) 0 := by
        simpa using ((hasDerivAt_id (0 : ℂ)).mul_const (u : ℂ)).cexp
      have hsl := hderiv.tendsto_slope_zero
      simpa [g] using hsl.congr' (by
        filter_upwards [self_mem_nhdsWithin] with z hz
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hz
        simp [hz, smul_eq_mul, div_eq_inv_mul])
    · have hopen : {z : ℂ | z ≠ 0} ∈ 𝓝 s := isOpen_ne.mem_nhds hs
      have hd : ContinuousAt (fun z : ℂ => (Complex.exp (z * (u : ℂ)) - 1) / z) s :=
        ((Complex.continuous_exp.comp (continuous_id.mul continuous_const)).sub continuous_const).continuousAt.div
          continuousAt_id hs
      exact hd.congr (by filter_upwards [hopen] with z hz; simp [g, hz])
  have hg_diff : ∀ s ∈ (Set.Ioo (-R) c ×ℂ Set.Ioo (-H) H) \ ({0} : Set ℂ), DifferentiableAt ℂ g s := by
    intro s hs
    have hs0 : s ≠ 0 := by simpa using hs.2
    have hopen : {z : ℂ | z ≠ 0} ∈ 𝓝 s := isOpen_ne.mem_nhds hs0
    have hd : DifferentiableAt ℂ (fun z : ℂ => (Complex.exp (z * (u : ℂ)) - 1) / z) s :=
      (((differentiableAt_id.mul_const (u : ℂ)).cexp).sub (differentiableAt_const 1)).div differentiableAt_id hs0
    exact hd.congr_of_eventuallyEq (by filter_upwards [hopen] with z hz; simp [g, hz])
  have hrect_g := Complex.integral_boundary_rect_eq_zero_of_differentiable_on_off_countable g
    (((-R : ℝ) : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ((c : ℂ) + (H : ℂ) * Complex.I)
    ({0} : Set ℂ) (Set.countable_singleton 0) hg_cont.continuousOn (by
      intro x hx
      apply hg_diff x
      simpa [min_eq_left (by linarith : -R ≤ c), max_eq_right (by linarith : -R ≤ c),
        min_eq_left (by linarith : -H ≤ H), max_eq_right (by linarith : -H ≤ H)] using hx)
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, mul_zero,
    Complex.ofReal_im, Complex.I_im, mul_one, sub_self, add_zero,
    Complex.add_im, Complex.mul_im, zero_add, smul_eq_mul] at hrect_g
  let f : ℂ → ℂ := fun s => Complex.exp (s * (u : ℂ)) / s
  have hedge1 : (∫ x in (-R)..c, g ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) =
      (∫ x in (-R)..c, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) := by
    have hne : ∀ x : ℝ, ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I) ≠ 0 := by
      intro x h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hint1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
      (cont_exp_div_horiz (neg_ne_zero.mpr hH.ne') u).intervalIntegrable (-R) c
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)) volume (-R) c :=
      (cont_inv_horiz (neg_ne_zero.mpr hH.ne')).intervalIntegrable (-R) c
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, f, hne x, ↓reduceIte, sub_div]
  have hedge2 : (∫ x in (-R)..c, g ((x : ℂ) + (H : ℂ) * Complex.I)) =
      (∫ x in (-R)..c, f ((x : ℂ) + (H : ℂ) * Complex.I)) -
      (∫ x in (-R)..c, (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) := by
    have hne : ∀ x : ℝ, ((x : ℂ) + (H : ℂ) * Complex.I) ≠ 0 := by
      intro x h0; have him := congrArg Complex.im h0; simp at him; linarith
    have hint1 : IntervalIntegrable (fun x : ℝ => f ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
      (cont_exp_div_horiz hH.ne' u).intervalIntegrable (-R) c
    have hint2 : IntervalIntegrable (fun x : ℝ => (1 : ℂ) / ((x : ℂ) + (H : ℂ) * Complex.I)) volume (-R) c :=
      (cont_inv_horiz hH.ne').intervalIntegrable (-R) c
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro x _
    simp only [g, f, hne x, ↓reduceIte, sub_div]
  have hedge3 : (∫ t in (-H)..H, g ((c : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-H)..H, (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) := by
    have hne : ∀ t : ℝ, ((c : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => f ((c : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_exp_div_vert hc.ne' u).intervalIntegrable (-H) H
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / ((c : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_inv_vert hc.ne').intervalIntegrable (-H) H
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g, f, hne t, ↓reduceIte, sub_div]
  have hedge4 : (∫ t in (-H)..H, g (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) =
      (∫ t in (-H)..H, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) -
      (∫ t in (-H)..H, (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) := by
    have hne : ∀ t : ℝ, (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) ≠ 0 := by
      intro t h0; have hre := congrArg Complex.re h0; simp at hre; linarith
    have hint1 : IntervalIntegrable (fun t : ℝ => f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_exp_div_vert (neg_ne_zero.mpr hR_pos.ne') u).intervalIntegrable (-H) H
    have hint2 : IntervalIntegrable (fun t : ℝ => (1 : ℂ) / (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)) volume (-H) H :=
      (cont_inv_vert (neg_ne_zero.mpr hR_pos.ne')).intervalIntegrable (-H) H
    rw [← intervalIntegral.integral_sub hint1 hint2]
    apply intervalIntegral.integral_congr
    intro t _
    simp only [g, f, hne t, ↓reduceIte, sub_div]
  rw [hedge1, hedge2, hedge3, hedge4] at hrect_g
  have hinv_rect := boundary_rect_inv_eq hR_pos hc hH
  simp only [smul_eq_mul] at hinv_rect
  set IC : ℂ := ∫ t in (-H)..H, f ((c : ℂ) + (t : ℂ) * Complex.I)
  set IL : ℂ := ∫ t in (-H)..H, f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)
  set IB : ℂ := ∫ x in (-R)..c, f ((x : ℂ) + ((-H : ℝ) : ℂ) * Complex.I)
  set IT : ℂ := ∫ x in (-R)..c, f ((x : ℂ) + (H : ℂ) * Complex.I)
  have hrect_f : ((IB - IT) + Complex.I * IC) - Complex.I * IL = 2 * (Real.pi : ℂ) * Complex.I := by
    linear_combination hrect_g + hinv_rect
  have hEq :
      perronInt c H u - 1 =
        (1 / (2 * Real.pi : ℂ)) * IL +
        (1 / (2 * Real.pi * Complex.I)) * IT -
        (1 / (2 * Real.pi * Complex.I)) * IB := by
    have hI : Complex.I ≠ 0 := Complex.I_ne_zero
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have hsolve : Complex.I * IC - 2 * (Real.pi : ℂ) * Complex.I = Complex.I * IL + IT - IB := by
      linear_combination hrect_f
    have hper : perronInt c H u = (1 / (2 * Real.pi : ℂ)) * IC := rfl
    rw [hper]
    field_simp [hI, hpi]
    linear_combination hsolve
  have hvert_norm : ‖(1 / (2 * Real.pi : ℂ)) * IL‖ ≤ ε := by
    rw [norm_mul]
    have hcoef : ‖(1 / (2 * Real.pi : ℂ))‖ = 1 / (2 * Real.pi) := by
      rw [norm_div, norm_one, show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
    rw [hcoef]
    have hpt : ∀ t ∈ Set.uIoc (-H) H, ‖f (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I)‖ ≤ 1 / R := by
      intro t _
      simp only [f, norm_div, Complex.norm_exp]
      have hre : ((((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I) * (u : ℂ)).re = -R * u := by simp
      rw [hre]
      have hexp : Real.exp (-R * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hden : R ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := by
        have hre2 : (((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I).re = -R := by simp
        calc
          R = |(((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I).re| := by rw [hre2, abs_neg, abs_of_pos hR_pos]
          _ ≤ ‖((-R : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := Complex.abs_re_le_norm _
      exact div_le_div₀ zero_le_one hexp hR_pos hden
    have hint_le := intervalIntegral.norm_integral_le_of_norm_le_const hpt
    have hlen : |H - -H| = 2 * H := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    rw [hlen] at hint_le
    have h1 : 1 / (2 * Real.pi) * ‖IL‖ ≤ H / (Real.pi * R) := by
      have := mul_le_mul_of_nonneg_left hint_le (by positivity : 0 ≤ 1 / (2 * Real.pi))
      have hrew : 1 / (2 * Real.pi) * (1 / R * (2 * H)) = H / (Real.pi * R) := by
        field_simp [Real.pi_ne_zero, hR_pos.ne']
      linarith
    have hR_big : H / (Real.pi * ε) ≤ R := le_trans (by linarith) (le_max_right _ _)
    have h2 : H / (Real.pi * R) ≤ ε := by
      rw [div_le_iff₀ (mul_pos Real.pi_pos hR_pos)]
      have := (div_le_iff₀ (mul_pos Real.pi_pos hε)).mp hR_big
      linarith
    linarith
  have hcoef_I : ‖(1 / (2 * Real.pi * Complex.I))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_I, mul_one,
      show (2 * Real.pi : ℂ) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl,
      Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
  have hexp_diff : |Real.exp (c * u) - Real.exp (-R * u)| ≤ Real.exp (c * u) := by
    have hle : Real.exp (-R * u) ≤ Real.exp (c * u) := Real.exp_le_exp.mpr (by nlinarith)
    rw [abs_of_nonneg (by linarith)]
    linarith [Real.exp_pos (-R * u)]
  have hhor1 : ‖(1 / (2 * Real.pi * Complex.I)) * IT‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * u) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_le (by linarith : -R ≤ c) hH hu.ne'
    rw [abs_of_pos hu] at h1
    have h2 : |Real.exp (c * u) - Real.exp (-R * u)| / (H * u) ≤ Real.exp (c * u) / (H * u) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le hu.le)
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * u)) = Real.exp (c * u) / (2 * Real.pi * H * u) := by
      ring
    linarith
  have hhor2 : ‖(1 / (2 * Real.pi * Complex.I)) * IB‖ ≤ Real.exp (c * u) / (2 * Real.pi * H * u) := by
    rw [norm_mul, hcoef_I]
    have h1 := norm_horiz_exp_int_neg_le (by linarith : -R ≤ c) hH hu.ne'
    rw [abs_of_pos hu] at h1
    have h2 : |Real.exp (c * u) - Real.exp (-R * u)| / (H * u) ≤ Real.exp (c * u) / (H * u) :=
      div_le_div_of_nonneg_right hexp_diff (mul_nonneg hH.le hu.le)
    have h3 := mul_le_mul_of_nonneg_left (le_trans h1 h2) (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hrew : 1 / (2 * Real.pi) * (Real.exp (c * u) / (H * u)) = Real.exp (c * u) / (2 * Real.pi * H * u) := by
      ring
    linarith
  rw [hEq]
  have htri1 := norm_sub_le ((1 / (2 * Real.pi : ℂ)) * IL + (1 / (2 * Real.pi * Complex.I)) * IT)
    ((1 / (2 * Real.pi * Complex.I)) * IB)
  have htri2 := norm_add_le ((1 / (2 * Real.pi : ℂ)) * IL) ((1 / (2 * Real.pi * Complex.I)) * IT)
  have hsum_eq : Real.exp (c * u) / (2 * Real.pi * H * u) + Real.exp (c * u) / (2 * Real.pi * H * u) =
      Real.exp (c * u) / (Real.pi * H * u) := by ring
  linarith

/-- Use the sharp cutoff whenever the logarithmic distance u is nonzero. -/
theorem perron_kernel {c H u : ℝ} (hc : 0 < c) (hH : 0 < H) (hu : u ≠ 0) :
    ‖(if 0 < u then (1 : ℂ) else 0) - (1 / (2 * Real.pi) : ℂ) *
      ∫ t in Set.Icc (-H) H, Complex.exp ((c + (t:ℂ)*Complex.I)*u) / (c + (t:ℂ)*Complex.I)‖ ≤
      10 * Real.exp (c*u) / (H * |u|) := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -H ≤ H),
    norm_sub_rev]
  have haux : Real.exp (c*u) / (Real.pi * H * |u|) ≤
      10 * Real.exp (c*u) / (H * |u|) := by
    rw [mul_assoc Real.pi]
    exact div_le_div₀ (by positivity) (by linarith [Real.exp_pos (c * u)]) (by positivity)
      (le_mul_of_one_le_left (by positivity) (by linarith [Real.two_le_pi]))
  apply le_trans _ haux
  rcases lt_or_gt_of_ne hu with h | h
  · rw [ite_eq_right (not_lt.mpr h.le), sub_zero]
    exact perronInt_neg_bound hc hH h
  · rw [ite_eq_left h, abs_of_pos h]
    exact perronInt_pos_bound hc hH h

/-- Near a half-integer cutoff, elementary separation of logarithms. -/
theorem abs_log_div_ge {x y : ℝ} (hx : 0 < x) (hy : 0 < y) (hyx : y ≤ 2 * x) :
    |x - y| / (2 * x) ≤ |Real.log (x / y)| := by
  by_cases hle : y ≤ x
  · have hge1 : 1 ≤ x / y := (one_le_div hy).mpr hle
    have hlog_nn : 0 ≤ Real.log (x / y) := Real.log_nonneg hge1
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hlog_nn]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hy hx)
    rw [Real.log_div hy.ne' hx.ne'] at h1
    rw [Real.log_div hx.ne' hy.ne']
    have h2 : (x - y) / x ≤ Real.log x - Real.log y := by
      have : y / x - 1 = -((x - y) / x) := by field_simp [hx.ne']; ring
      linarith
    have h3 : (x - y) / (2 * x) ≤ (x - y) / x := by
      rw [div_le_div_iff₀ (by positivity) hx]
      nlinarith
    linarith
  · push Not at hle
    have hlt1 : x / y < 1 := (div_lt_one hy).mpr hle
    have hlog_np : Real.log (x / y) ≤ 0 := (Real.log_nonpos_iff (div_pos hx hy).le).mpr hlt1.le
    rw [abs_of_neg (by linarith), abs_of_nonpos hlog_np]
    have h1 := Real.log_le_sub_one_of_pos (div_pos hx hy)
    have h2 : (y - x) / y ≤ -Real.log (x / y) := by
      have : x / y - 1 = -((y - x) / y) := by field_simp [hy.ne']; ring
      linarith
    have h3 : (y - x) / (2 * x) ≤ (y - x) / y :=
      div_le_div_of_nonneg_left (by linarith) hy hyx
    have hneg : -(x - y) / (2 * x) = (y - x) / (2 * x) := by ring
    rw [hneg]
    linarith

end ShellAnalysis
