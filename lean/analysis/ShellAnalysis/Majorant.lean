import ShellAnalysis.MajorantSize

/-!
# Top coverage and reduction to one prime polynomial (§4.1)

The proof applies the analytic hypothesis at two different cutoffs.
At log X = (3/2) log H the whole polynomial is bounded absolutely.
At log X = H/m only powers of exponent at least two are discarded.
-/

noncomputable section
namespace ShellAnalysis
open Real Set Filter

/-- Conditions shared by all levels and all t in one block. -/
structure FormulaBlock (C K t₀ Y T : ℝ) : Prop where
  coeff : 0 < C
  mass : 0 < K
  formula : FormulaBound C t₀
  harmonic : ∀ a ≥ (1:ℝ), (∑ p ∈ primeCutoff a, 1/(p:ℝ)) ≤ K * (1+log a)
  tpos : 0 < T
  height : t₀ ≤ T
  shift : 1 ≤ Y
  shift_log : log Y ≤ 2 * log (log T)
  size : MajorantSize C K (log T)

namespace FormulaBlock
variable {C K t₀ Y T : ℝ}

private theorem log_loss (h : FormulaBlock C K t₀ Y T)
    {a : ℝ} (ha : 1 ≤ a) :
    max (log (1/(1/Y*a))) 0 ≤ 2*log (log T) := by
  have hp := zero_lt_one.trans_le h.shift
  have ha' := zero_lt_one.trans_le ha
  rw [show 1/(1/Y*a) = Y/a by field_simp]
  refine max_le ((Real.log_le_log (by positivity) (div_le_self hp.le ha)).trans h.shift_log) ?_
  linarith [h.size.jlarge]

/-- The same error H^(1/4)/20 bounds the discarded terms for every
cutoff and gives an absolute bound after factoring out √X. -/
theorem cutoff (h : FormulaBlock C K t₀ Y T) {t a : ℝ}
    (ht : t ∈ Icc T (2*T)) (ha : log (log T)/2 ≤ a)
    (ha' : a ≤ (log T)^(2/3 : ℝ)) :
    CoeffBound C (1/Y) a ∧
    zetaLog (1/2+1/Y) t ≤ ‖primePoly a (explicitPrime (1/Y) a) t‖ +
      log T/a * (1 + max (log (Y/a)) 0) + (log T)^(1/4 : ℝ)/20 ∧
    ‖primePoly a (explicitPrime (1/Y) a) t‖ ≤ √(exp a) * ((log T)^(1/4 : ℝ)/20) := by
  have hj := h.size.jlarge
  have hj' : 1 ≤ log (log T) := by linarith
  have hh := h.size.large
  have hp := zero_lt_one.trans_le h.shift
  have ha₁ : 1 ≤ a := by linarith
  have ha₀ := zero_lt_one.trans_le ha₁
  have hα : 0 < 1/Y := by positivity
  have hr := Real.log_le_log h.tpos ht.1
  obtain ⟨hc, hmain⟩ := h.formula t (1/Y) a (h.height.trans ht.1) hα
    ((div_le_one hp).mpr h.shift) (by linarith [Real.pi_le_four])
    (ha'.trans (Real.rpow_le_rpow (by linarith) hr (by norm_num)))
    (by rw [one_div, one_div, inv_inv]; linarith [h.shift_log])
  have ham : a ≤ log T := ha'.trans (by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh (show (2/3:ℝ) ≤ 1 by norm_num))
  have hsum : (∑ p ∈ primeCutoff a, 1/(p:ℝ)) ≤ K * (1+log (log T)) :=
    (h.harmonic a ha₁).trans (mul_le_mul_of_nonneg_left
      (by linarith [Real.log_le_log ha₀ ham]) h.mass.le)
  have hK := h.coeff
  have hj₀ : 0 < log (log T) := by linarith
  have hn := h.log_loss ha₁
  obtain ⟨hloss, htop⟩ := h.size.loss h.coeff h.mass
  refine ⟨hc, ?_, ?_⟩
  · have htail : ‖powerTail (1/Y) a t‖ + C ≤ (log T)^(1/4 : ℝ)/20 := by
      refine le_trans ?_ hloss
      exact add_le_add ((hc.powerTail_le h.coeff ha₀ hj' hn t).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hsum (by norm_num)) (by positivity)))
        le_rfl
    have ht' : 0 < t := h.tpos.trans_le ht.1
    have hlog : log (t/(2*π)) ≤ log T := by
      apply Real.log_le_log (by positivity)
      rw [div_le_iff₀ (by positivity)]
      exact ht.2.trans (by nlinarith [Real.two_le_pi, h.tpos])
    obtain ⟨h₁,h₂⟩ := log_exp_loss (mul_pos hα ha₀)
    rw [show 1/(1/Y*a) = Y/a by field_simp] at h₂
    have hb := mul_le_mul (div_le_div_of_nonneg_right hlog ha₀.le) h₂ h₁
      (div_nonneg (by linarith) ha₀.le)
    have h₃ := (Complex.re_le_norm
      (primePoly a (explicitPrime (1/Y) a) t + powerTail (1/Y) a t)).trans (norm_add_le _ _)
    linarith
  · refine (hc.primePoly_le h.coeff ha₀ hj' hn t).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_mul_of_nonneg_left hsum (show 0 ≤ 3*C*log (log T) by positivity)).trans htop)
      (by positivity)

theorem top (h : FormulaBlock C K t₀ Y T) {t : ℝ} (ht : t ∈ Icc T (2*T)) :
    zetaLog (1/2+1/Y) t ≤ 3/2 * log T := by
  let H := log T
  let a := 3/2 * log H
  have hh : 1 ≤ H := h.size.large
  have hj : 20 ≤ log H := h.size.jlarge
  have ha : 1 ≤ a := by unfold a; linarith
  have ha' := zero_lt_one.trans_le ha
  have hh' := zero_lt_one.trans_le hh
  have hj' : 0 < log H := by linarith
  obtain ⟨_, hb, hp⟩ := h.cutoff (a := a) ht
    (show log H / 2 ≤ a by unfold a; linarith) h.size.cutoff
  have hl := h.log_loss ha
  have hy := zero_lt_one.trans_le h.shift
  rw [show 1/(1/Y*a) = Y/a by field_simp] at hl
  have hd : H/a * (1 + max (log (Y/a)) 0) ≤ 7/5 * H := by
    refine (mul_le_mul_of_nonneg_left (add_le_add le_rfl hl)
      (show 0 ≤ H/a by positivity)).trans ?_
    change H/a * (1+2*log H) ≤ _
    unfold a
    field_simp
    linarith
  have hv : H^(1/4 : ℝ) ≤ H := by
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_le hh (show (1/4:ℝ) ≤ 1 by norm_num)
  rw [← mul_div_assoc, h.size.top_power] at hp
  refine hb.trans ?_
  change _ + H/a * (1 + max (log (Y/a)) 0) + H^(1/4:ℝ)/20 ≤ 3/2*H
  change ‖primePoly a (explicitPrime (1/Y) a) t‖ ≤ H/20 at hp
  linarith

/-- At cutoff a = H/m, the prime terms alone must cross m.
The same coefficients work for every t in the block. -/
theorem prime_large (h : FormulaBlock C K t₀ Y T) {m : ℝ}
    (hl : (log T)^(1/3 : ℝ) ≤ m) (hu : m ≤ 2*log T / log (log T)) :
    let a := log T/m
    PrimeCoeffBound (6*C) (log m) a (explicitPrime (1/Y) a) ∧
    ∀ t ∈ Icc T (2*T), m * (log m + max (log (Y / log T)) 0 + 3) <
      zetaLog (1/2+1/Y) t → m < ‖primePoly a (explicitPrime (1/Y) a) t‖ := by
  let H := log T
  let a := H/m
  have hj := h.size.jlarge
  have hh := h.size.large
  have hp := zero_lt_one.trans_le hh
  have hm₁ := (Real.one_le_rpow hh (show 0 ≤ (1/3:ℝ) by norm_num)).trans hl
  have hm := zero_lt_one.trans_le hm₁
  have hj' : 0 < log (log T) := by linarith
  have ha : log (log T)/2 ≤ a := by
    rw [show a = log T/m from rfl, le_div_iff₀ hm]
    linarith [(le_div_iff₀ hj').mp hu]
  have ha₀ : 0 < a := by linarith
  have ha' : a ≤ (log T)^(2/3:ℝ) := by
    apply (div_le_iff₀ hm).mpr
    have hprod := mul_le_mul_of_nonneg_left hl (Real.rpow_pos_of_pos hp (2/3)).le
    rw [← Real.rpow_add hp, show (2/3:ℝ)+1/3 = 1 by norm_num, Real.rpow_one] at hprod
    exact hprod
  have hu' := Real.log_le_log (Real.rpow_pos_of_pos hp _) hl
  rw [Real.log_rpow hp] at hu'
  dsimp only
  constructor
  · have hc := (h.cutoff ⟨le_rfl, show T ≤ 2*T by linarith [h.tpos]⟩ ha ha').1
    exact hc.prime h.coeff ha₀ ((h.log_loss (show 1 ≤ a by linarith)).trans (by linarith))
  · intro t ht hlarge
    have hb := (h.cutoff ht ha ha').2.1
    have hy := zero_lt_one.trans_le h.shift
    have hy' : 0 < Y / log T := div_pos hy hp
    have hl' : max (log (Y/a)) 0 ≤ log m + max (log (Y / log T)) 0 := by
      rw [show Y/a = m * (Y/log T) by unfold a H; field_simp, Real.log_mul hm.ne' hy'.ne']
      exact max_le (add_le_add le_rfl (le_max_left _ _))
        (add_nonneg (Real.log_nonneg hm₁) (le_max_right _ _))
    have ht' : (log T)^(1/4:ℝ)/20 ≤ m := by
      have := (Real.rpow_le_rpow_of_exponent_le hh
        (show (1/4:ℝ) ≤ 1/3 by norm_num)).trans hl
      linarith
    rw [show log T/a = m by unfold a H; field_simp] at hb
    change m < ‖primePoly a (explicitPrime (1/Y) a) t‖
    linarith [mul_le_mul_of_nonneg_left hl' hm.le]


/-- The exact floor/ceiling endpoints used by CoveredBlock. -/
theorem reduction {x τ : ℝ} (h : FormulaBlock C K t₀ (ShellAnalysis.height τ x) T) :
    PrimeReduction (6*C) τ x T := by
  let H := log T
  let J := log H
  let m₀ := ⌈H^(1/3 : ℝ)⌉₊
  let N := ⌊2*H/J⌋₊
  have hj : 0 < J := lt_of_lt_of_le (by norm_num) h.size.jlarge
  have hh : 0 < H := zero_lt_one.trans_le h.size.large
  constructor
  · intro t ht
    have hn : (N:ℝ) ≤ (m₀ : ℝ) + (N-m₀ : ℕ) := by
      exact_mod_cast (show N ≤ m₀ + (N-m₀) by omega)
    have hn' : 2*H/J - 1 ≤ (m₀ : ℝ) + (N-m₀ : ℕ) := by
      have hf : 2*H/J < (N:ℝ)+1 := Nat.lt_floor_add_one _
      linarith
    refine (h.top ht).trans ((h.size.terminal hn').trans ?_)
    exact mul_le_mul_of_nonneg_left (le_add_of_le_of_nonneg
      (le_add_of_nonneg_right (le_max_right _ _)) (by norm_num)) (by positivity)
  · intro j hj'
    change j < N-m₀ at hj'
    have hl : H^(1/3 : ℝ) ≤ (m₀:ℝ) + j :=
      (Nat.le_ceil _).trans (le_add_of_nonneg_right (Nat.cast_nonneg j))
    have hu : (m₀:ℝ) + j ≤ 2*H/J := by
      have : m₀+j ≤ N := by omega
      exact (show (m₀:ℝ)+j ≤ N by exact_mod_cast this).trans (Nat.floor_le (by positivity))
    obtain ⟨hb, ht⟩ := h.prime_large hl hu
    exact ⟨_, hb, ht⟩

end FormulaBlock

/-- Uniform reduction of the top coverage and all nonterminal events to
prime polynomials. The only analytic majorant hypothesis is Lemma21.
The reciprocal-prime bound, higher powers, floor endpoints and error
absorption are proved here. -/
theorem eventually_prime_reduction (h : Lemma21) (τ : ℝ)
    (hτ : 0 ≤ τ) (hτ' : τ ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ x : ℝ in atTop, ∀ T ∈ Icc (lowHeight x) (x^2),
      PrimeReduction K τ x T := by
  obtain ⟨C, t₀, hc, hf⟩ := h
  obtain ⟨K, hk, hm⟩ := prime_harmonic
  refine ⟨6*C, by positivity, ?_⟩
  obtain ⟨H₀, hs⟩ := eventually_atTop.mp (eventually_majorant_size C K)
  have hz : Tendsto (fun x : ℝ => log (log x)) atTop atTop :=
    tendsto_log_atTop.comp tendsto_log_atTop
  have ht : Tendsto (fun x : ℝ => (log x)^(1/3 : ℝ)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/3)).comp tendsto_log_atTop
  have hratio : ∀ᶠ Z : ℝ in atTop, 10*log Z ≤ Z := by
    have hsmall := (isLittleO_log_rpow_atTop (show 0 < (1:ℝ) by norm_num)).const_mul_left 10
    filter_upwards [hsmall.eventuallyLE, eventually_gt_atTop (0:ℝ)] with Z hZ hp
    simp only [Real.rpow_one, Real.norm_of_nonneg hp.le, Real.norm_eq_abs] at hZ
    exact (le_abs_self _).trans hZ
  filter_upwards [tendsto_log_atTop.eventually_gt_atTop 0, hz.eventually_ge_atTop 1,
    ht.eventually_ge_atTop t₀, ht.eventually_ge_atTop H₀, eventually_two_lt_height τ,
    hz.eventually hratio] with x hL hZ h₀ h₁ hY hratio'
  intro T hT
  have hpos : 0 < lowHeight x := exp_pos _
  have hH := Real.log_le_log hpos hT.1
  rw [lowHeight, Real.log_exp] at hH
  have ht₀ : t₀ ≤ T := (h₀.trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))).trans hT.1
  have hY₁ : 1 ≤ height τ x := by
    rw [height, Real.sqrt_eq_rpow]
    linarith
  refine FormulaBlock.reduction (K := K) (t₀ := t₀)
    ⟨hc, hk, hf, hm, hpos.trans_le hT.1, ht₀, hY₁, ?_, hs _ (h₁.trans hH)⟩
  have hJ := Real.log_le_log (Real.rpow_pos_of_pos hL _) hH
  rw [Real.log_rpow hL] at hJ
  have hz' := zero_lt_one.trans_le hZ
  have hterm := mul_le_mul_of_nonneg_left hratio' (show 0 ≤ 1+τ by positivity)
  have hterm' := mul_le_mul_of_nonneg_right hτ' hz'.le
  rw [height, Real.log_mul (by positivity) (by positivity), Real.log_sqrt hL.le,
    Real.log_rpow hz']
  linarith

end ShellAnalysis
