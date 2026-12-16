import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A pointwise coefficient estimate for (2.1)

After extracting the term at j = 0, the change in the reciprocal
denominator contributes a harmonic series weighted by y(1-y). The
change in the exponential contributes a geometric series whose sum
is bounded independently of v.
-/

noncomputable section
namespace ShellAnalysis
open Real

def coeffTerm (v y : ℝ) (j : ℕ) : ℝ :=
  y*((j:ℝ)+1) * (Real.exp (-v*((j:ℝ)+y)) / ((j:ℝ)+y) -
    Real.exp (-v*((j:ℝ)+2-y)) / ((j:ℝ)+2-y))

theorem coeffTerm_bound {v y : ℝ} (hv : 0 < v) (hy : 0 < y) (hy' : y ≤ 1) (j : ℕ) :
    0 ≤ coeffTerm v y j ∧ coeffTerm v y j ≤
      (if j = 0 then 1 else 0) + 2*y*(1-y) * (Real.exp (-v*j)/(j:ℝ)) +
        (1-Real.exp (-2*v)) * Real.exp (-v*j) := by
  let A := (j:ℝ) + y
  let B := (j:ℝ) + 2 - y
  have hA : 0 < A := by unfold A; positivity
  have hAB : A ≤ B := by unfold A B; linarith
  have hB := hA.trans_le hAB
  have hge : exp (-v * B) ≤ exp (-v * A) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hAB (by linarith))
  have hpos : 0 ≤ 1-exp (-2*v) :=
    sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
  constructor
  · apply mul_nonneg (by positivity)
    exact sub_nonneg.mpr (div_le_div₀ (exp_pos _).le hge hA hAB)
  by_cases hj : j = 0
  · subst j
    simp only [coeffTerm, Nat.cast_zero, zero_add, ite_true, div_zero, mul_zero, add_zero]
    apply le_add_of_le_of_nonneg _ (mul_nonneg hpos (exp_pos _).le)
    have hb : 0 < 2-y := by linarith
    calc
      _ ≤ y * (exp (-v*y)/y) := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_left (sub_le_self _ (by positivity)) hy.le
      _ = exp (-v*y) := mul_div_cancel₀ _ hy.ne'
      _ ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hj₀ : 0 < (j:ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hj)
  have hjA : (j:ℝ) ≤ A := by unfold A; linarith
  have hjB : (j:ℝ)+1 ≤ B := by unfold B; linarith
  have he : exp (-v * A) ≤ exp (-v * j) :=
    exp_le_exp.mpr (mul_le_mul_of_nonpos_left hjA (by linarith))
  have he' : exp (-2*v) * exp (-v * j) ≤ exp (-v * B) := by
    rw [← exp_add, exp_le_exp]
    unfold B
    nlinarith
  have hdiff : exp (-v*A) - exp (-v*B) ≤ (1-exp (-2*v)) * exp (-v*j) := by
    linarith only [he, he']
  have hratio : ((j:ℝ)+1)/B ≤ 1 := (div_le_one hB).mpr hjB
  rw [ite_eq_right hj, zero_add]
  calc
    coeffTerm v y j =
        2*y*(1-y) * (((j:ℝ)+1)/B * (exp (-v*A)/A)) +
        y * (((j:ℝ)+1)/B) * (exp (-v*A) - exp (-v*B)) := by
      change y*((j:ℝ)+1) * (exp (-v*A)/A - exp (-v*B)/B) = _
      field_simp
      unfold A B
      ring
    _ ≤ _ := by
      apply add_le_add
      · apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by positivity) (sub_nonneg.mpr hy'))
        exact (mul_le_of_le_one_left (by positivity) hratio).trans
          (div_le_div₀ (exp_pos _).le he hj₀ hjA)
      · have hr : y * (((j:ℝ)+1)/B) ≤ 1 :=
          (mul_le_of_le_one_right hy.le hratio).trans hy'
        exact (mul_le_of_le_one_left (sub_nonneg.mpr hge) hr).trans hdiff

end ShellAnalysis
