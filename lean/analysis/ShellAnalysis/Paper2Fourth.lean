import ShellAnalysis.Paper2Point

/-! # Paper 2, §7. Fourth moments and ordered additive quadruples

The order of both pairs agrees with the signed difference convention
in V07.energy. Integrating over one period removes every unequal pair
of frequencies, including for arbitrary complex coefficients. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset MeasureTheory

private def fourthWeight (c : ℕ → ℂ) (p q : ℕ × ℕ) :=
  (c p.1 * star (c p.2)) * (star (c q.1) * c q.2)

private def fourthTerm (c : ℕ → ℂ) (p q : ℕ × ℕ) (t : ℝ) : ℂ :=
  fourthWeight c p q *
    Complex.exp (((((p.1+q.2:ℕ):ℂ)-((p.2+q.1:ℕ):ℂ)) * (2*(π:ℂ)*Complex.I)) * (t:ℂ))

private theorem fourth_expand (D : Finset ℕ) (c : ℕ → ℂ) (t : ℝ) :
    (↑(‖trigPoly D c t‖^4) : ℂ) = ∑ p ∈ D ×ˢ D, ∑ q ∈ D ×ˢ D, fourthTerm c p q t := by
  let w (n : ℕ) := Complex.exp ((2 * π * (n:ℝ) * t : ℝ) * Complex.I)
  let z (n : ℕ) := c n * w n
  have h₁ : (↑(‖trigPoly D c t‖^2) : ℂ) = ∑ p ∈ D ×ˢ D, z p.1 * star (z p.2) := by
    rw [sum_product,← sum_mul_sum D D z (fun n => star (z n)),← star_sum,
      Complex.star_def,Complex.mul_conj,Complex.sq_norm]
    rfl
  have h₂ : (↑(‖trigPoly D c t‖^2) : ℂ) = ∑ p ∈ D ×ˢ D, star (z p.1) * z p.2 := by
    rw [sum_product,← sum_mul_sum D D (fun n => star (z n)) z,← star_sum,mul_comm,
      Complex.star_def,Complex.mul_conj,Complex.sq_norm]
    rfl
  rw [show ‖trigPoly D c t‖^4 = ‖trigPoly D c t‖^2 * ‖trigPoly D c t‖^2 by ring,
    Complex.ofReal_mul]
  refine (congrArg₂ (· * ·) h₁ h₂).trans ?_
  rw [sum_mul]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun q _ => ?_
  have he : (w p.1 * star (w p.2)) * (star (w q.1) * w q.2) =
      Complex.exp (((((p.1+q.2:ℕ):ℂ)-((p.2+q.1:ℕ):ℂ)) * (2*(π:ℂ)*Complex.I)) * (t:ℂ)) := by
    simp only [w,Complex.star_def,← Complex.exp_conj,map_mul,Complex.conj_ofReal,
      Complex.conj_I,← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [fourthTerm,fourthWeight,← he]
  simp only [z,star_mul]
  ring

private theorem fourth_integral (p q : ℕ × ℕ) (c : ℕ → ℂ) :
    (∫ t in (0:ℝ)..1, fourthTerm c p q t) =
      if p.1 + q.2 = p.2 + q.1 then fourthWeight c p q else 0 := by
  split
  · rename_i he
    simp only [fourthTerm,he,sub_self,zero_mul,Complex.exp_zero,mul_one,
      intervalIntegral.integral_const,sub_zero,one_smul]
  · rename_i he
    let z := (((p.1+q.2:ℕ):ℂ)-((p.2+q.1:ℕ):ℂ)) * (2*(π:ℂ)*Complex.I)
    have hz : z ≠ 0 := by
      have hd : ((p.1+q.2:ℕ):ℂ) ≠ ((p.2+q.1:ℕ):ℂ) := by exact_mod_cast he
      exact mul_ne_zero (sub_ne_zero.mpr hd)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero))
          Complex.I_ne_zero)
    have h : Complex.exp z = 1 := by
      convert Complex.exp_int_mul_two_pi_mul_I (((p.1+q.2:ℕ):ℤ)-((p.2+q.1:ℕ):ℤ)) using 2
      unfold z
      push_cast
      rfl
    unfold fourthTerm
    rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hz,Complex.ofReal_one,
      Complex.ofReal_zero,mul_one,mul_zero,Complex.exp_zero,h,sub_self,zero_div,mul_zero]

private theorem fourth_formula (D : Finset ℕ) (c : ℕ → ℂ) :
    (↑(∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly D c t‖^4) : ℂ) =
      ∑ p ∈ D ×ˢ D, ∑ q ∈ D ×ˢ D,
        if p.1 + q.2 = p.2 + q.1 then fourthWeight c p q else 0 := by
  have hi (p : ℕ × ℕ) : Continuous (fun t => ∑ q ∈ D ×ˢ D, fourthTerm c p q t) := by
    unfold fourthTerm
    fun_prop
  have hj (p q : ℕ × ℕ) : Continuous (fourthTerm c p q) := by
    unfold fourthTerm
    fun_prop
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_ofReal]
  simp_rw [fourth_expand]
  rw [intervalIntegral.integral_finsetSum (fun p _ => (hi p).intervalIntegrable _ _)]
  refine sum_congr rfl fun p _ => ?_
  rw [intervalIntegral.integral_finsetSum (fun q _ => (hj p q).intervalIntegrable _ _)]
  exact sum_congr rfl fun q _ => fourth_integral p q c

theorem fourth_le_energy (D : Finset ℕ) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly D c t‖^4) ≤ V07.energy D := by
  rw [← Complex.ofReal_re (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly D c t‖^4),
    fourth_formula,Complex.re_sum,V07.energy]
  refine sum_le_sum fun p _ => ?_
  rw [Complex.re_sum]
  refine sum_le_sum fun q _ => ?_
  split
  · refine (Complex.re_le_norm _).trans ?_
    simp only [fourthWeight,norm_mul,norm_star]
    have hpair (a b : ℕ) : ‖c a‖ * ‖c b‖ ≤ 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) (hc b)).trans (hc a)
    exact (mul_le_of_le_one_right (by positivity) (hpair _ _)).trans (hpair _ _)
  · exact le_rfl

theorem fourth_eq_energy (D : Finset ℕ) :
    (∫ t in Set.Icc (0:ℝ) 1, ‖trigPoly D (fun _ => 1) t‖^4) = V07.energy D := by
  apply Complex.ofReal_injective
  rw [fourth_formula,V07.energy,Complex.ofReal_sum]
  refine sum_congr rfl fun p _ => ?_
  rw [Complex.ofReal_sum]
  refine sum_congr rfl fun q _ => ?_
  split <;> simp [fourthWeight]

end ShellAnalysis.Paper2
