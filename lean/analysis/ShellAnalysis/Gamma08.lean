import ShellAnalysis.Dispersion07

/-!
# The gamma mixture in Paper 1 v0.8, §8.3

The moments below use Lebesgue integrals, with exact real constants.
They evaluate the profile and the resulting scalar coefficient independently
of the analytic estimates used to transfer it to the Mertens bound.
-/

noncomputable section
namespace ShellAnalysis.V08
open ShellAnalysis.V07 Real MeasureTheory Set

/-- Edge weight in §8.3. -/
def gammaProfile (w : ℝ) : ℝ := 1 - exp (-w) * (1 + 3*w/4 + 3*w^2/8)

private def P (w : ℝ) : ℝ := 1 + 3*w/4 + 3*w^2/8

/-- Polynomial multiplying the exponential in the closed convolution. -/
def gammaQuintic (w : ℝ) : ℝ :=
  5 + 4*w + 3*w^2/2 + 11*w^3/32 + 3*w^4/64 + 3*w^5/640

/-- The edge coefficient profile in closed form. -/
def gammaG (w : ℝ) : ℝ := w - 5 + exp (-w) * gammaQuintic w

def gammaCost : ℝ := 2 * ∫ w : ℝ in Ioi 0, (1 - gammaProfile w)^2

def gammaVariance : ℝ := 4 * ∫ w : ℝ in Ioi 0, exp (-w) * (gammaG w)^2

/-- Derivative of the weight from §8.3. -/
theorem gamma_derivative (w : ℝ) :
    HasDerivAt gammaProfile (exp (-w) * (1/4 + 3*w^2/8)) w := by
  have h := (((hasDerivAt_const w (1:ℝ)).add
    (((hasDerivAt_id' w).const_mul (3:ℝ)).div_const 4)).add
    (((hasDerivAt_pow 2 w).const_mul (3:ℝ)).div_const 8))
  have hd := (((hasDerivAt_id' w).neg.exp).mul h).const_sub (1:ℝ)
  convert hd using 1 <;> try rfl
  norm_num
  ring

theorem gamma_strictMono : StrictMono gammaProfile := by
  apply strictMono_of_deriv_pos
  intro w
  rw [(gamma_derivative w).deriv]
  positivity

theorem gamma_profile_bounds {w : ℝ} (hw : 0 < w) :
    0 < gammaProfile w ∧ gammaProfile w < 1 := by
  have hz : gammaProfile 0 = 0 := by norm_num [gammaProfile]
  refine ⟨hz ▸ gamma_strictMono hw, ?_⟩
  unfold gammaProfile
  exact sub_lt_self _ (by positivity)

/-- The coefficient of the first-order normalization loss in §8.3. -/
theorem gamma_mass : (∫ w : ℝ in Ioi 0, 1 - gammaProfile w) = 5/2 := by
  have hm (j : ℕ) := monomial_value j (by norm_num : (0:ℝ) < 1)
  have h := ((hm 0).add ((hm 1).scale (3/4))).add ((hm 2).scale (3/8))
  convert h.2 using 1
  · apply integral_congr_ae
    filter_upwards with w
    unfold gammaProfile
    simp only [one_mul]
    ring
  · norm_num [Nat.factorial]

private lemma cost_value :
    LaplaceValue (fun w => (1 - gammaProfile w)^2) (389/256) := by
  have hm (j : ℕ) := monomial_value j (by norm_num : (0:ℝ) < 2)
  have h := (((((hm 0).add ((hm 1).scale (3/2))).add ((hm 2).scale (21/16))).add
    ((hm 3).scale (9/16))).add ((hm 4).scale (9/64)))
  convert h using 1
  · funext w
    rw [show -(2*w) = -w + -w by ring, exp_add]
    unfold gammaProfile
    ring
  · norm_num [Nat.factorial]

theorem gamma_cost : gammaCost = 389/128 := by
  rw [gammaCost, cost_value.2]
  norm_num

private lemma linear_square :
    LaplaceValue (fun w => (w-5)^2 * exp (-w)) 17 := by
  have hm (j : ℕ) := monomial_value j (by norm_num : (0:ℝ) < 1)
  have h := (((hm 0).scale 25).add ((hm 1).scale (-10))).add (hm 2)
  convert h using 1
  · funext w
    simp only [one_mul]
    ring
  · norm_num [Nat.factorial]

private lemma cross_term :
    LaplaceValue (fun w => 2*(w-5)*gammaQuintic w * exp (-(2*w))) (-2183/64) := by
  have hm (j : ℕ) := monomial_value j (by norm_num : (0:ℝ) < 2)
  have h₁ := (((hm 0).scale (-50)).add ((hm 1).scale (-30))).add ((hm 2).scale (-7))
  have h₂ := ((hm 3).scale (-7/16)).add ((hm 4).scale (7/32))
  have h₃ := ((hm 5).scale (3/64)).add ((hm 6).scale (3/320))
  convert (h₁.add h₂).add h₃ using 1
  · funext w
    unfold gammaQuintic
    ring
  · norm_num [Nat.factorial]

private lemma quintic_square :
    LaplaceValue (fun w => (gammaQuintic w)^2 * exp (-(3*w))) (799883/46656) := by
  have hm (j : ℕ) := monomial_value j (by norm_num : (0:ℝ) < 3)
  have h₁ := (((hm 0).scale 25).add ((hm 1).scale 40)).add ((hm 2).scale 31)
  have h₂ := ((hm 3).scale (247/16)).add ((hm 4).scale (175/32))
  have h₃ := ((hm 5).scale (93/64)).add ((hm 6).scale (1517/5120))
  have h₄ := ((hm 7).scale (237/5120)).add ((hm 8).scale (111/20480))
  have h₅ := ((hm 9).scale (9/20480)).add ((hm 10).scale (9/409600))
  convert ((h₁.add h₂).add h₃).add (h₄.add h₅) using 1
  · funext w
    unfold gammaQuintic
    ring
  · norm_num [Nat.factorial]

/-- The exact integral of the square after exponential weighting. -/
theorem gamma_variance : gammaVariance = 407/2916 := by
  have h : LaplaceValue (fun w => exp (-w) * gammaG w ^ 2) (407/11664) := by
    convert (linear_square.add cross_term).add quintic_square using 1
    · funext w
      rw [show -(2*w) = -w + -w by ring, show -(3*w) = -w + (-w + -w) by ring,
        exp_add, exp_add, exp_add]
      unfold gammaG
      ring
    · norm_num
  rw [gammaVariance, h.2]
  norm_num

/-- Exact coefficient of v0.8 after the scalar optimization at the limiting
dispersion parameter. This statement makes no claim on M(x) by itself. -/
theorem paper08_coefficient :
    √(8 * gammaVariance * exp (gammaCost - 1) / (66/107)) =
      √((8 * 407 * 107 / (2916 * 66)) * exp (261/128)) := by
  rw [gamma_variance, gamma_cost, show (389:ℝ)/128 - 1 = 261/128 by norm_num]
  congr 1
  ring

-- Antiderivatives for the two linear terms and the polynomial cross term
-- in the convolution. Keeping the integrand as a product gives a direct
-- proof that the convolution agrees with gammaG.
private def tailPoly (t : ℝ) := exp (-t) * (5/2 + 3*t/2 + 3*t^2/8)

private lemma tail_deriv (t : ℝ) :
    HasDerivAt tailPoly (-(exp (-t) * P t)) t := by
  have h := (((hasDerivAt_const t ((5:ℝ)/2)).add
    (((hasDerivAt_id' t).const_mul (3:ℝ)).div_const 2)).add
    (((hasDerivAt_pow 2 t).const_mul (3:ℝ)).div_const 8))
  convert ((hasDerivAt_id' t).neg.exp).mul h using 1 <;> try rfl
  unfold P
  norm_num
  ring

private def crossPrimitive (w t : ℝ) :=
  (9/320)*t^5 + (-9*w/128)*t^4 + (3*w^2/64 - 3*w/32 + 1/16)*t^3 +
    (9*w^2/64 - 3*w/32)*t^2 + P w*t

private lemma cross_deriv (w t : ℝ) :
    HasDerivAt (crossPrimitive w) (P t * P (w-t)) t := by
  have h₅ := (hasDerivAt_pow 5 t).const_mul ((9:ℝ)/320)
  have h₄ := (hasDerivAt_pow 4 t).const_mul (-9*w/128)
  have h₃ := (hasDerivAt_pow 3 t).const_mul (3*w^2/64 - 3*w/32 + 1/16)
  have h₂ := (hasDerivAt_pow 2 t).const_mul (9*w^2/64 - 3*w/32)
  have h₁ := (hasDerivAt_id' t).const_mul (P w)
  convert (((h₅.add h₄).add h₃).add h₂).add h₁ using 1 <;> try rfl
  unfold P
  norm_num
  ring

private def primitive (w t : ℝ) :=
  t + tailPoly t - tailPoly (w-t) + exp (-w) * crossPrimitive w t

private lemma primitive_deriv (w t : ℝ) :
    HasDerivAt (primitive w) (gammaProfile t * gammaProfile (w-t)) t := by
  have hs := (tail_deriv (w-t)).comp t ((hasDerivAt_id' t).const_sub w)
  have h := (((hasDerivAt_id' t).add (tail_deriv t)).sub hs).add
    ((cross_deriv w t).const_mul (exp (-w)))
  convert h using 1 <;> try rfl
  change (1-exp (-t)*P t)*(1-exp (-(w-t))*P (w-t)) = _
  rw [show exp (-w) = exp (-t) * exp (-(w-t)) by rw [← exp_add]; congr 1; ring]
  ring

/-- The convolution in §8.3 is precisely the polynomial-exponential
expression integrated in gamma_variance. -/
theorem gamma_convolution (w : ℝ) :
    (∫ t in (0:ℝ)..w, gammaProfile t * gammaProfile (w-t)) = gammaG w := by
  have hc : Continuous gammaProfile :=
    continuous_iff_continuousAt.mpr fun x => (gamma_derivative x).continuousAt
  have hi : IntervalIntegrable (fun t => gammaProfile t * gammaProfile (w-t))
      volume 0 w :=
    (hc.mul (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => primitive_deriv w t) hi]
  unfold primitive tailPoly crossPrimitive P gammaG gammaQuintic
  simp only [sub_self, sub_zero, neg_zero, exp_zero]
  ring

/-- Growth and positivity used by the mixed-moment argument in §6. -/
theorem gamma_convolution_bounds {w : ℝ} (hw : 0 < w) : 0 < gammaG w ∧ gammaG w ≤ w := by
  have hc : Continuous gammaProfile :=
    continuous_iff_continuousAt.mpr fun x => (gamma_derivative x).continuousAt
  have hi : IntervalIntegrable (fun t => gammaProfile t * gammaProfile (w-t))
      volume 0 w :=
    (hc.mul (hc.comp (continuous_const.sub continuous_id))).intervalIntegrable _ _
  rw [← gamma_convolution]
  constructor
  · apply intervalIntegral.intervalIntegral_pos_of_pos_on hi _ hw
    intro t ht
    exact mul_pos (gamma_profile_bounds ht.1).1 (gamma_profile_bounds (sub_pos.mpr ht.2)).1
  · have hf {t : ℝ} (ht : 0 ≤ t) : 0 ≤ gammaProfile t ∧ gammaProfile t ≤ 1 := by
      rcases eq_or_lt_of_le ht with h|h
      · rw [← h]
        norm_num [gammaProfile]
      exact ⟨(gamma_profile_bounds h).1.le, (gamma_profile_bounds h).2.le⟩
    calc
      _ ≤ ∫ _t in (0:ℝ)..w, (1:ℝ) := by
        apply intervalIntegral.integral_mono_on hw.le hi intervalIntegrable_const
        intro t ht
        exact (mul_le_mul_of_nonneg_right (hf ht.1).2 (hf (sub_nonneg.mpr ht.2)).1).trans
          (by rw [one_mul]; exact (hf (sub_nonneg.mpr ht.2)).2)
      _ = w := by simp

/-- The actual weighted integral of the self-convolution, with no
hypothesis about the formula obtained by evaluating the convolution. -/
theorem gamma_variance_integral :
    4 * (∫ w : ℝ in Ioi 0, exp (-w) *
       (∫ t in (0:ℝ)..w, gammaProfile t * gammaProfile (w-t))^2) = 407/2916 := by
  simp_rw [gamma_convolution]
  exact gamma_variance

end ShellAnalysis.V08
