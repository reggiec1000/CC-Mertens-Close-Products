import ShellAnalysis.Coefficient

/-! # Paper 1, §6. The prime coefficients at the upper edge

For the lower comparison the harmonic series starts at j+1. The
inequality (j+y)(j+2-y) ≤ (j+1)² keeps its leading coefficient exact.
The upper comparison starts at j and pays separately for j=0. -/
namespace ShellAnalysis.V08
open Real

private theorem coeff_geom_bound {v : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) :
    v ≤ 2*(1-exp (-v)) := by
  have h : (1+v)*exp (-v) ≤ 1 := by
    rw [exp_neg, ← div_eq_mul_inv,div_le_one (exp_pos _),add_comm]
    exact add_one_le_exp _
  have hd := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hv.le))
  linarith only [h,mul_nonneg (show 0 ≤ 1-v by linarith only [hv']) hd]

theorem prime_coeff_term {v y : ℝ} (hv : 0 < v) (hv' : v ≤ 1/2) (hy : 1/2 ≤ y)
    (hy' : y ≤ 1) (j : ℕ) :
    2*y*(1-y) * (exp (-v*((j:ℝ)+1))/((j:ℝ)+1)) ≤ coeffTerm v y j ∧
    coeffTerm v y j ≤ 2*y*(1-y) * ((if j = 0 then 2 else 0) + exp (-v*j)/(j:ℝ)) +
      4*(1-y)*((1-exp (-v))*exp (-v*j)) := by
  let A := (j:ℝ) + y
  let B := (j:ℝ) + 2 - y
  let N := (j:ℝ) + 1
  have hj := Nat.cast_nonneg (α := ℝ) j
  have hy₀ : 0 < y := by linarith only [hy]
  have hy₁ := sub_nonneg.mpr hy'
  have hA : 0 < A := by unfold A; positivity
  have hN : 0 < N := by unfold N; positivity
  have hAN : A ≤ N := by unfold A N; linarith only [hy']
  have hNB : N ≤ B := by unfold N B; linarith only [hy']
  have hB := hN.trans_le hNB
  have he : exp (-v*A) ≤ exp (-v*j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (le_add_of_nonneg_right hy₀.le)
      (neg_nonpos.mpr hv.le))
  have he' : exp (-v*B) ≤ exp (-v*A) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left (hAN.trans hNB) (neg_nonpos.mpr hv.le))
  have hratio : N/B ≤ 1 := (div_le_one hB).mpr hNB
  have hdiff : exp (-v*A)-exp (-v*B) ≤ 4*(1-y)*((1-exp (-v))*exp (-v*j)) := by
    have hx : exp (-v*B) = exp (-v*A)*exp (-(2*(1-y)*v)) := by
      rw [← exp_add]
      congr 1
      unfold A B
      ring
    have hl : 1-exp (-(2*(1-y)*v)) ≤ 4*(1-y)*(1-exp (-v)) := by
      linarith only [add_one_le_exp (-(2*(1-y)*v)),
        mul_le_mul_of_nonneg_left (coeff_geom_bound hv hv') hy₁]
    rw [hx]
    calc
      _ = exp (-v*A)*(1-exp (-(2*(1-y)*v))) := by ring
      _ ≤ exp (-v*j)*(4*(1-y)*(1-exp (-v))) :=
        mul_le_mul he hl (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))) (exp_pos _).le
      _ = _ := by ring
  have heq : coeffTerm v y j =
      2*y*(1-y) * (N/B*(exp (-v*A)/A)) + y*(N/B)*(exp (-v*A)-exp (-v*B)) := by
    change y*N*(exp (-v*A)/A-exp (-v*B)/B) = _
    field_simp
    unfold A B
    ring
  rw [heq]
  constructor
  · apply le_add_of_le_of_nonneg _ (mul_nonneg (by positivity) (sub_nonneg.mpr he'))
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hh : B*A ≤ N*N := by unfold A B N; nlinarith only [sq_nonneg (1-y)]
    change exp (-v*N)/N ≤ _
    rw [div_mul_div_comm]
    calc
      _ = N*exp (-v*N)/(N*N) := by field_simp
      _ ≤ _ := div_le_div₀ (by positivity)
        (mul_le_mul_of_nonneg_left (exp_le_exp.mpr
          (mul_le_mul_of_nonpos_left hAN (neg_nonpos.mpr hv.le))) hN.le) (by positivity) hh
  · apply add_le_add
    · apply mul_le_mul_of_nonneg_left _ (by positivity)
      refine (mul_le_of_le_one_left (by positivity : 0 ≤ exp (-v*A)/A) hratio).trans ?_
      by_cases hz : j = 0
      · rw [ite_eq_left hz,hz,Nat.cast_zero,div_zero,add_zero,div_le_iff₀ hA]
        have h₀ : exp (-v*A) ≤ 1 := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr hv.le) hA.le)
        have ha : 1/2 ≤ A := by unfold A; linarith only [hy,hj]
        linarith only [h₀,ha]
      · rw [ite_eq_right hz,zero_add]
        exact div_le_div₀ (exp_pos _).le he (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
          (le_add_of_nonneg_right hy₀.le)
    · have hr : y*(N/B) ≤ 1 := (mul_le_of_le_one_right hy₀.le hratio).trans hy'
      exact (mul_le_of_le_one_left (sub_nonneg.mpr he') hr).trans hdiff

end ShellAnalysis.V08
