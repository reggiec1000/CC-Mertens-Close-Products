import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Paper v0.7, the exponent arithmetic for Lemma 6.2

The seven size conditions below are the strict versions of the seven
inequalities of Lemma 2.6. The analytic discrepancy estimate itself is
external to these proofs. Here θ is the modulus exponent, v the spectral
exponent, and e the small parameter ε.
-/

noncomputable section
namespace ShellAnalysis.V07
open Real Filter Topology

/-- Endpoint where the last two margins vanish for e = 0 and v = 7/32. -/
theorem pascadi_endpoint :
    (5 - 4*(7/32 : ℝ)) / (8 - 6*(7/32)) = 66/107 := by norm_num

/-- All seven differences of exponents at the exact split, in paper order. -/
theorem pascadi_margins (θ e v : ℝ) :
    let n := 1 - θ - 10*e
    let l := 2*θ - 1 + 20*e
    let Δ := 5 - 4*v - (8 - 6*v)*θ
    n + n + l = 1 ∧
    θ - (1-e)/2 = θ - 1/2 + e/2 ∧
    -5*e + n + l - θ = 5*e ∧
    2/3 - 11*e - (-5*e + n + l) = 2/3 - θ - 16*e ∧
    3 + 4*θ - (9*n + 8*l) = 2 - 3*θ - 70*e ∧
    1 - 2*e - θ - n = 8*e ∧
    2 - 17*e + 2*θ - (4*n + 7*l + 2*v*(n-l)) = Δ - (117-60*v)*e ∧
    6 - 4*v - 5*e + 2*θ - ((12-6*v)*n + (11-6*v)*l) = Δ - (105-60*v)*e := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> ring

/-- Uniform choice of e for the whole spectral interval. -/
theorem pascadi_epsilon {θ : ℝ} (ht : 1/2 ≤ θ) (ht' : θ < 66/107) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ e : ℝ, 0 < e → e < δ →
      1000*e < 66/107 - θ ∧ 0 < 2*θ - 1 + 20*e ∧
      2*θ - 1 + 20*e < 1 - θ - 10*e := by
  refine ⟨(66/107 - θ)/1000, by linarith, ?_⟩
  intro e he he'
  exact ⟨by linarith, by linarith, by linarith⟩

/-- The seven strict inequalities in the actual scales of Lemma 2.6. -/
structure PascadiBox (x e v N L R : ℝ) : Prop where
  lower : x ^ ((1-e)/2) < R
  middle : R < x ^ (-5*e)*N*L
  upper : x ^ (-5*e)*N*L < x ^ ((2:ℝ)/3 - 11*e)
  ninth : N^9 * L^8 < x^3 * R^4
  first : N < x ^ (1-2*e) / R
  spectral₁ : N^4 * L^7 * (max 1 (N/L)) ^ (2*v) < x ^ (2-17*e) * R^2
  spectral₂ : N ^ (12-6*v) * L ^ (11-6*v) < x ^ (6-4*v-5*e) * R^2

/-- Even after perturbing each exponent by at most e/100, the last two
conditions are hardest at v = 7/32. This works also at θ = 1/2. -/
theorem pascadi_box {θ e v n l r x : ℝ}
    (ht : 1/2 ≤ θ) (he : 0 < e) (he' : 1000*e < 66/107 - θ)
    (hv : v ≤ 7/32) (hx : 1 < x)
    (hn : |n - (1 - θ - 10*e)| ≤ e/100)
    (hl : |l - (2*θ - 1 + 20*e)| ≤ e/100)
    (hr : |r - θ| ≤ e/100) :
    PascadiBox x e v (x ^ n) (x ^ l) (x ^ r) := by
  have hx₀ : 0 < x := zero_lt_one.trans hx
  obtain ⟨hn₁,hn₂⟩ := abs_le.mp hn
  obtain ⟨hl₁,hl₂⟩ := abs_le.mp hl
  obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
  have hnl : l < n := by linarith only [he', he, hn₁, hl₂]
  have hsum : n+l < 2/3 := by linarith only [he', he, hn₂, hl₂]
  have hpow (a : ℝ) (k : ℕ) : (x ^ a) ^ k = x ^ (a * k) := by
    rw [rpow_mul hx₀.le, rpow_natCast]
  constructor
  · apply rpow_lt_rpow_of_exponent_lt hx
    linarith only [ht, he, hr₁]
  · rw [← rpow_add hx₀, ← rpow_add hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    linarith only [hn₁, hl₁, hr₂, he]
  · rw [← rpow_add hx₀, ← rpow_add hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    linarith only [hn₂, hl₂, he', he]
  · rw [hpow, hpow, hpow, ← rpow_natCast x 3, ← rpow_add hx₀, ← rpow_add hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    norm_num
    linarith only [hn₂, hl₂, hr₁, he', he]
  · rw [← rpow_sub hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    linarith only [hn₂, hr₂, he]
  · have hml : 1 ≤ x ^ n / x ^ l :=
      (one_le_div (rpow_pos_of_pos hx₀ l)).mpr
        (rpow_lt_rpow_of_exponent_lt hx hnl).le
    rw [max_eq_right hml, ← rpow_sub hx₀, ← rpow_mul hx₀.le, hpow, hpow, hpow,
      ← rpow_add hx₀, ← rpow_add hx₀, ← rpow_add hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hnl.le),
      hn₂, hl₂, hr₁, he', he]
  · rw [← rpow_mul hx₀.le, ← rpow_mul hx₀.le, hpow, ← rpow_add hx₀, ← rpow_add hx₀]
    apply rpow_lt_rpow_of_exponent_lt hx
    norm_num
    linarith only [mul_le_mul_of_nonneg_right hv (sub_nonneg.mpr hsum.le),
      hn₂, hl₂, hr₁, he', he]

/-- The o(1) perturbations in Lemma 6.2. The thresholds for the exponents
do not depend on the spectral exponent. -/
theorem eventually_pascadi_box {ι : Type*} {p : Filter ι} {θ e : ℝ}
    {n l r x : ι → ℝ} (ht : 1/2 ≤ θ) (he : 0 < e)
    (he' : 1000*e < 66/107 - θ) (hx : Tendsto x p atTop)
    (hn : Tendsto n p (𝓝 (1 - θ - 10*e)))
    (hl : Tendsto l p (𝓝 (2*θ - 1 + 20*e)))
    (hr : Tendsto r p (𝓝 θ)) :
    ∀ᶠ i in p, ∀ v : ℝ, v ≤ 7/32 →
      PascadiBox (x i) e v ((x i) ^ (n i)) ((x i) ^ (l i)) ((x i) ^ (r i)) := by
  have hd : 0 < e/100 := by positivity
  filter_upwards [hx.eventually_gt_atTop 1, (Metric.tendsto_nhds.mp hn) _ hd,
    (Metric.tendsto_nhds.mp hl) _ hd, (Metric.tendsto_nhds.mp hr) _ hd]
    with i hi hni hli hri
  intro v hv
  rw [Real.dist_eq] at hni hli hri
  exact pascadi_box ht he he' hv hi hni.le hli.le hri.le

open MeasureTheory Set

/-- Integrability as well as the value is needed to combine the three
terms in the square of the edge profile. -/
def LaplaceValue (f : ℝ → ℝ) (a : ℝ) : Prop :=
  Integrable f (volume.restrict (Ioi 0)) ∧ (∫ t : ℝ in Ioi 0, f t) = a

lemma LaplaceValue.add {f g : ℝ → ℝ} {a b : ℝ}
    (hf : LaplaceValue f a) (hg : LaplaceValue g b) :
    LaplaceValue (fun t => f t + g t) (a + b) := by
  exact ⟨hf.1.add hg.1, by rw [integral_add hf.1 hg.1, hf.2, hg.2]⟩

lemma LaplaceValue.scale {f : ℝ → ℝ} {a : ℝ}
    (hf : LaplaceValue f a) (b : ℝ) : LaplaceValue (fun t => b * f t) (b * a) := by
  exact ⟨hf.1.const_mul b, by rw [integral_const_mul, hf.2]⟩

lemma monomial_value (j : ℕ) {c : ℝ} (hc : 0 < c) :
    LaplaceValue (fun w => w^j * exp (-(c*w))) ((1/c)^(j+1) * j.factorial) := by
  have h := integral_rpow_mul_exp_neg_mul_Ioi
    (show 0 < (j:ℝ)+1 by positivity) hc
  rw [Gamma_nat_eq_factorial, ← Nat.cast_one (R := ℝ), ← Nat.cast_add,
      rpow_natCast] at h
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right, rpow_natCast] at h
  refine ⟨?_, h⟩
  by_contra hn
  have hzero := integral_undef hn
  have hp : 0 < (1/c)^(j+1) * (j.factorial : ℝ) :=
    mul_pos (by positivity) (by exact_mod_cast Nat.factorial_pos j)
  exact hp.ne' (h.symm.trans hzero)

private lemma quadratic_value (A B C : ℝ) {c : ℝ} (hc : 0 < c) :
    LaplaceValue (fun w => (A*w^2+B*w+C)*exp (-(c*w)))
      (2*A/c^3 + B/c^2 + C/c) := by
  have h := (((monomial_value 2 hc).scale A).add
    ((monomial_value 1 hc).scale B)).add ((monomial_value 0 hc).scale C)
  convert h using 1
  · funext w
    ring
  · norm_num [Nat.factorial]
    ring

/-- Weighted variance of the closed-form profile from §7.
The convolution identity producing that profile is a separate step. -/
def slopeVariance (β : ℝ) : ℝ :=
  let q := 2/β
  4 * ∫ w : ℝ in Ioi 0, exp (-w) * (w-q + (w+q)*exp (-(β*w)))^2

/-- Evaluation by integration of the three polynomial-exponential terms.
Only the closed formula for the profile enters the definition. -/
theorem slope_variance {β : ℝ} (hb : 0 < β) :
    let q := 2/β
    slopeVariance β = 4 * (2-2*q+q^2 + 4/(1+β)^3 - 2*q^2/(1+β)
      + 2/(1+2*β)^3 + 2*q/(1+2*β)^2 + q^2/(1+2*β)) := by
  let q := 2/β
  have h := ((quadratic_value 1 (-2*q) (q^2) zero_lt_one).add
    (quadratic_value 2 0 (-2*q^2) (show 0 < 1+β by positivity))).add
    (quadratic_value 1 (2*q) (q^2) (show 0 < 1+2*β by positivity))
  have heq : (fun w : ℝ => exp (-w) * (w-q + (w+q)*exp (-(β*w)))^2) =
      (fun w => (1*w^2 + -2*q*w + q^2)*exp (-(1*w)) +
      (2*w^2 + 0*w + -2*q^2)*exp (-((1+β)*w)) +
      (1*w^2 + 2*q*w + q^2)*exp (-((1+2*β)*w))) := by
    funext w
    rw [one_mul w, show -((1+β)*w) = -w + -(β*w) by ring,
      show -((1+2*β)*w) = -w + (-(β*w) + -(β*w)) by ring,
      exp_add, exp_add, exp_add]
    ring
  dsimp only [slopeVariance]
  change 4 * (∫ w : ℝ in Ioi 0, exp (-w) * (w-q + (w+q)*exp (-(β*w)))^2) = _
  rw [heq, h.2]
  dsimp only [q]
  ring

/-- Rational variance used at the v0.7 slope. -/
theorem slope_variance_four_ninths : slopeVariance (4/9) = 3395584/10793861 := by
  rw [slope_variance (by norm_num : (0:ℝ) < 4/9)]
  norm_num

/-- §8.1 maximization with a equal to the weighted variance times
exp (1+A) / 4. The bound applies before clipping or passing to limits. -/
theorem compact_cost {a η ξ d : ℝ} (ha : 0 < a) (hη : 0 < η)
    (hξ : 0 ≤ ξ) (hd : 0 < d) :
    ξ / d * (log (a*d) - η*ξ) ≤ a * exp (-2) / η := by
  have h₁ : log (a*d) - η*ξ ≤ a*d * exp (-(η*ξ)-1) := by
    rw [← exp_log (mul_pos ha hd)] -- normalize the factor on the right
    rw [log_exp, ← exp_add]
    linarith only [add_one_le_exp (log (a*d) + (-(η*ξ)-1))]
  have h₂ : η*ξ * exp (-(η*ξ)-1) ≤ exp (-2) := by
    have h : η*ξ ≤ exp (η*ξ-1) := by linarith only [add_one_le_exp (η*ξ-1)]
    refine (mul_le_mul_of_nonneg_right h (exp_pos _).le).trans_eq ?_
    rw [← exp_add, show η*ξ - 1 + (-(η*ξ)-1) = -2 by ring]
  refine (mul_le_mul_of_nonneg_left h₁ (div_nonneg hξ hd.le)).trans ?_
  apply (le_div_iff₀ hη).mpr
  calc
    _ = a * (η*ξ * exp (-(η*ξ)-1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left h₂ ha.le

theorem compact_cost_attained {a η : ℝ} (ha : 0 < a) (hη : 0 < η) :
    (1/η)/(exp 2/a) * (log (a * (exp 2/a)) - η*(1/η)) = a * exp (-2) / η := by
  rw [mul_div_cancel₀ _ ha.ne', log_exp, exp_neg]
  field_simp
  ring

/-- §8.2. Both the lower bound and attainability, for any positive rate. -/
theorem perron_optimum {ω : ℝ} (hω : 0 < ω) :
    (∀ b : ℝ, 0 < b → 2*√ω ≤ 1/b + ω*b) ∧
      0 < 1/√ω ∧ 1/(1/√ω) + ω*(1/√ω) = 2*√ω := by
  have hs := sq_sqrt hω.le
  have hs' := sqrt_pos.mpr hω
  refine ⟨?_, by positivity, ?_⟩
  · intro b hb
    apply (mul_le_mul_iff_left₀ hb).mp
    rw [add_mul, div_mul_cancel₀ _ hb.ne']
    nlinarith only [sq_nonneg (√ω * b - 1), congrArg (fun t => t * b^2) hs]
  · field_simp
    linarith only [hs]

/-- Substitution into the optimized coefficient of Theorem 1.
The endpoint η = 66/107 is a limiting parameter in the paper. -/
theorem paper07_coefficient :
    2 * √(2 * slopeVariance (4/9) * exp (1/(4/9)-1) / (66/107)) =
      √((8 * 3395584 * 107 / (10793861 * 66)) * exp (5/4)) := by
  rw [slope_variance_four_ninths, show 1/((4:ℝ)/9)-1 = 5/4 by norm_num]
  conv_lhs => lhs; rw [← sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  rw [← sqrt_mul (by norm_num : (0:ℝ) ≤ 2^2)]
  congr 1
  ring

end ShellAnalysis.V07
