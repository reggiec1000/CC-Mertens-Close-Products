import ShellAnalysis.Paper2LocalData
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Paper 2, §5. The diagonal on an integral number of periods

Expanding the square of the finite Fourier polynomial reduces the
integral to exponential integrals at integer frequencies. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real MeasureTheory

theorem trigPoly_cont (D : Finset ℕ) (c : ℕ → ℂ) : Continuous (trigPoly D c) := by
  unfold trigPoly
  fun_prop

theorem trigPoly_period (D : Finset ℕ) (c : ℕ → ℂ) (v : ℝ) (n : ℤ) :
    trigPoly D c (v + n) = trigPoly D c v := by
  unfold trigPoly
  refine Finset.sum_congr rfl fun d _ => ?_
  have h : ((2 * π * (d:ℝ) * (v+n) : ℝ) : ℂ) * Complex.I =
      ((2 * π * (d:ℝ) * v : ℝ) : ℂ) * Complex.I +
        (↑((d:ℤ)*n) : ℂ) * (2 * (π:ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h,Complex.exp_add,Complex.exp_int_mul_two_pi_mul_I,mul_one]

private def localPair (c : ℕ → ℂ) (d e : ℕ) (v : ℝ) : ℂ :=
  (c d * star (c e)) *
    Complex.exp ((((d:ℂ) - e) * (2 * (π:ℂ) * Complex.I)) * (v:ℂ))

private theorem local_expand (D : Finset ℕ) (c : ℕ → ℂ) (v : ℝ) :
    (↑(‖trigPoly D c v‖ ^ 2) : ℂ) = ∑ d ∈ D, ∑ e ∈ D, localPair c d e v := by
  rw [trigPoly,Complex.sq_norm,← Complex.mul_conj,map_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [localPair,Complex.star_def,map_mul,mul_mul_mul_comm]
  simp only [← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem local_off {d e : ℕ} (hne : e ≠ d) (N : ℕ) (c : ℕ → ℂ) :
    (∫ v in -(N:ℝ)..(N:ℝ), localPair c d e v) = 0 := by
  let z := ((d:ℂ) - e) * (2 * (π:ℂ) * Complex.I)
  have hz : z ≠ 0 := by
    have hd : (d:ℂ) ≠ e := by exact_mod_cast hne.symm
    exact mul_ne_zero (sub_ne_zero.mpr hd)
      (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_ne_zero)) Complex.I_ne_zero)
  have h : Complex.exp (z * ((N:ℝ):ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (((d:ℤ)-e)*N) using 2
    unfold z
    push_cast
    ring
  unfold localPair
  rw [intervalIntegral.integral_const_mul,integral_exp_mul_complex hz,
    Complex.ofReal_neg,mul_neg,Complex.exp_neg,h,inv_one,sub_self,zero_div,mul_zero]

theorem local_parseval (D : Finset ℕ) (c : ℕ → ℂ) (N : ℕ) :
    (∫ v in -(N:ℝ)..(N:ℝ), ‖trigPoly D c v‖^2) = (2*(N:ℝ)) * ∑ d ∈ D, ‖c d‖^2 := by
  have hi (d : ℕ) : Continuous (fun v => ∑ e ∈ D, localPair c d e v) := by
    unfold localPair
    fun_prop
  have hj (d e : ℕ) : Continuous (localPair c d e) := by
    unfold localPair
    fun_prop
  apply Complex.ofReal_injective
  rw [← intervalIntegral.integral_ofReal,Complex.ofReal_mul,Complex.ofReal_sum,Finset.mul_sum]
  simp_rw [local_expand]
  rw [intervalIntegral.integral_finsetSum (fun d _ => (hi d).intervalIntegrable _ _)]
  refine Finset.sum_congr rfl fun d hd => ?_
  rw [intervalIntegral.integral_finsetSum (fun e _ => (hj d e).intervalIntegrable _ _),
    Finset.sum_eq_single_of_mem d hd]
  · have h (v : ℝ) : localPair c d d v = (↑(‖c d‖^2) : ℂ) := by
      simp only [localPair,Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,
        sub_self,zero_mul,Complex.exp_zero,mul_one]
    simp_rw [h]
    rw [intervalIntegral.integral_const,Complex.real_smul,sub_neg_eq_add,← two_mul]
  · exact fun e _ hne => local_off hne N c

end ShellAnalysis.Paper2
