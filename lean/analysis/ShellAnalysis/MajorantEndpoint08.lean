import ShellAnalysis.Coefficient

/-! # Paper 1, Appendix A.1. The endpoint at displacement 2

Retain the attenuation in the normalized coefficient series. At the
endpoint this gives a geometric majorant in b with ratio p⁻², summable
over all primes even before using the additional square-root factor.
-/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

private theorem endpoint_series {v y : ℝ} (hv : 1 ≤ v) (hy : 0 < y) (hy' : y ≤ 1) :
    |∑' j : ℕ, coeffTerm v y j| ≤ 2 * exp (-v*y) := by
  have hv₀ := zero_lt_one.trans_le hv
  have hhalf : exp (-v) ≤ 1/2 := by
    rw [exp_neg, ← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [hv,add_one_le_exp v])
  have h (j : ℕ) : coeffTerm v y j ≤ (1/2:ℝ)^j * exp (-v*y) := by
    have hj := Nat.cast_nonneg (α := ℝ) j
    have hB : 0 < (j:ℝ)+2-y := by linarith
    have hA : y*((j:ℝ)+1) ≤ (j:ℝ)+y := by
      linarith only [mul_le_mul_of_nonneg_left hy' hj]
    calc
      _ ≤ y*((j:ℝ)+1) * (exp (-v*((j:ℝ)+y)) / ((j:ℝ)+y)) :=
        mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) (by positivity)
      _ ≤ exp (-v*((j:ℝ)+y)) :=
        (mul_le_mul_of_nonneg_right hA (by positivity)).trans_eq
          (mul_div_cancel₀ _ (by positivity))
      _ ≤ _ := by
        rw [mul_add, exp_add, exp_mul_natCast]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (exp_pos _).le hhalf _) (exp_pos _).le
  have hg := (hasSum_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2)
    (by norm_num)).mul_right (exp (-v*y))
  rw [abs_of_nonneg (tsum_nonneg fun j => (coeffTerm_bound hv₀ hy hy' j).1)]
  exact ((coefficient_sum hv₀ hy hy').1.tsum_le_tsum h hg.summable).trans_eq
    (hg.tsum_eq.trans (by norm_num))

/-- Uniform in both the exponent b and the cutoff, throughout its support. -/
theorem endpoint_coefficient {a : ℝ} {p b : ℕ} (ha : 1 ≤ a) (hp : Nat.Prime p)
    (hb : 1 ≤ b) (hz : (b:ℝ)*log p ≤ a) :
    ‖explicitCoeff 2 a p b‖ ≤ 2 * (((p:ℝ)^2)⁻¹)^b := by
  have ha₀ := zero_lt_one.trans_le ha
  have hb' : (1:ℝ) ≤ b := by exact_mod_cast hb
  have hb₀ := zero_lt_one.trans_le hb'
  have hp' : 1 < (p:ℝ) := Nat.one_lt_cast.mpr hp.one_lt
  let y := (b:ℝ)*log p/a
  have hy : 0 < y := div_pos (mul_pos hb₀ (log_pos hp')) ha₀
  have hy' : y ≤ 1 := (div_le_one ha₀).mpr hz
  have hdecay : exp (-(2*a)*y) = (((p:ℝ)^2)⁻¹)^b := by
    have hsq : exp (2*log p) = (p:ℝ)^2 := by
      simpa only [Nat.cast_ofNat, exp_log (zero_lt_one.trans hp')] using
        exp_natCast_mul 2 (log p)
    have he : -(2*a)*y = -((b:ℝ)*(2*log p)) := by unfold y; field_simp
    rw [he,exp_neg,exp_natCast_mul,hsq,inv_pow]
  rw [explicitCoeff_norm (by norm_num : (0:ℝ) < 2) ha₀ hp hb hz]
  refine (div_le_self (abs_nonneg _) hb').trans ?_
  exact (endpoint_series (by linarith only [ha] : 1 ≤ 2*a) hy hy').trans_eq
    (congrArg (2 * ·) hdecay)

private theorem power_sum {S : Finset ℕ} {x : ℝ}
    (hS : ∀ b ∈ S, 1 ≤ b) (hx : 0 ≤ x) (hx' : x ≤ 1/2) :
    (∑ b ∈ S, x^b) ≤ 2*x := by
  have hzero : 0 ∉ S := fun h => Nat.not_succ_le_zero _ (hS _ h)
  have hlt : x < 1 := hx'.trans_lt (by norm_num)
  have hg := hasSum_geometric_of_lt_one hx hlt
  have hf := hg.summable.sum_le_tsum (insert 0 S) (fun _ _ => by positivity)
  rw [sum_insert hzero,pow_zero,hg.tsum_eq] at hf
  have hpos := sub_pos.mpr hlt
  rw [← one_div, le_div_iff₀ hpos] at hf
  have hsum : 0 ≤ ∑ b ∈ S, x^b := sum_nonneg fun _ _ => by positivity
  linarith only [hf,mul_le_mul_of_nonneg_left hx' hsum]

private theorem endpoint_at_prime {a : ℝ} (ha : 1 ≤ a) (t : ℝ)
    (p : ℕ) (hp : p ∈ primeCutoff a) :
    ‖scaled (explicitPrime 2 a) p * wave p t +
      ∑ b ∈ higherPowers a p, explicitCoeff 2 a p b / ((√(p:ℝ):ℂ)^b) * wave (p^b) t‖ ≤
      4 * ((p:ℝ)^2)⁻¹ := by
  obtain ⟨hpr,hcut⟩ := mem_primeCutoff.mp hp
  have hp₂ : (2:ℝ) ≤ p := by exact_mod_cast hpr.two_le
  have hlog := (log_le_iff_le_exp (Nat.cast_pos.mpr hpr.pos)).mpr hcut
  let S := insert 1 (higherPowers a p)
  have hs (b : ℕ) (h : b ∈ S) : 1 ≤ b ∧ (b:ℝ)*log p ≤ a := by
    rcases mem_insert.mp h with rfl|h
    · simpa using hlog
    obtain ⟨hlo,hhi⟩ := mem_filter.mp h
    exact ⟨le_trans (by decide : 1 ≤ 2) (mem_Ico.mp hlo).1,hhi⟩
  have h₁ : 1 ∉ higherPowers a p :=
    fun h => (by decide : ¬ (2:ℕ) ≤ 1) (mem_Ico.mp (mem_filter.mp h).1).1
  let w (b : ℕ) := explicitCoeff 2 a p b / ((√(p:ℝ):ℂ)^b) * wave (p^b) t
  have hw : w 1 = scaled (explicitPrime 2 a) p * wave p t := by
    simp only [w,pow_one,scaled,explicitPrime]
  have hx : ((p:ℝ)^2)⁻¹ ≤ 1/2 := by
    rw [← one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by nlinarith only [hp₂])
  change ‖scaled (explicitPrime 2 a) p * wave p t + ∑ b ∈ higherPowers a p, w b‖ ≤ _
  rw [← hw, ← sum_insert h₁]
  calc
    _ ≤ ∑ b ∈ S, 2 * (((p:ℝ)^2)⁻¹)^b := by
      refine (norm_sum_le _ _).trans (sum_le_sum fun b hb => ?_)
      have hb' := hs b hb
      unfold w
      rw [norm_mul,norm_wave,mul_one,norm_div,norm_pow,Complex.norm_real,
        Real.norm_of_nonneg (sqrt_nonneg _)]
      exact (div_le_self (norm_nonneg _) (one_le_pow₀
        (Real.one_le_sqrt.mpr (by linarith only [hp₂])))).trans
        (endpoint_coefficient ha hpr hb'.1 hb'.2)
    _ ≤ _ := by
      rw [← mul_sum]
      exact (mul_le_mul_of_nonneg_left
        (power_sum (fun b hb => (hs b hb).1) (by positivity) hx)
        (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)

/-- The entire prime and prime-power contribution at β = 2 is O(1). -/
theorem majorant_endpoint : ∃ C : ℝ, ∀ a t : ℝ, 1 ≤ a →
    ‖primePoly a (explicitPrime 2 a) t + powerTail 2 a t‖ ≤ C := by
  have h := Real.summable_nat_pow_inv.mpr (by decide : 1 < (2:ℕ))
  refine ⟨4 * ∑' p : ℕ, ((p:ℝ)^2)⁻¹, ?_⟩
  intro a t ha
  rw [primePoly, powerTail, ← sum_add_distrib]
  refine (norm_sum_le _ _).trans ((sum_le_sum (endpoint_at_prime ha t)).trans ?_)
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (h.sum_le_tsum _ (fun _ _ => by positivity)) (by norm_num)

end ShellAnalysis.V08
