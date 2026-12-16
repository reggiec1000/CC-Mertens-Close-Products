import ShellAnalysis.Paper2LocalParseval

/-! # Paper 2, §5. A discrete multiplicity bound gives the arc integral

The change of variable is performed on the real line after reducing
each center modulo one. This retains a full translated interval for
each center, even when the radius exceeds one. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real MeasureTheory Set

private theorem arcs_overlap_integral {ι : Type} (s : Finset ι) (l r : ι → ℝ)
    {a b M : ℝ} (f : ℝ → ℝ) (hf : Continuous f) (hpos : ∀ t, 0 ≤ f t)
    (hsub : ∀ i, Icc (l i) (r i) ⊆ Icc a b)
    (hov : ∀ t : ℝ, ((s.filter fun i => t ∈ Icc (l i) (r i)).card : ℝ) ≤ M) :
    (∑ i ∈ s, ∫ t in Icc (l i) (r i), f t) ≤ M * ∫ t in Icc a b, f t := by
  let g (i : ι) := (Icc (l i) (r i)).indicator f
  have hi : Integrable f (volume.restrict (Icc a b)) := hf.integrableOn_Icc
  have hg (i : ι) (_ : i ∈ s) : Integrable (g i) (volume.restrict (Icc a b)) :=
    hi.indicator measurableSet_Icc
  have he (i : ι) : (∫ t in Icc a b, g i t) = ∫ t in Icc (l i) (r i), f t := by
    rw [show g i = (Icc (l i) (r i)).indicator f from rfl,
      setIntegral_indicator measurableSet_Icc,inter_eq_right.mpr (hsub i)]
  simp_rw [← he]
  rw [← integral_finsetSum s hg,← integral_const_mul]
  refine integral_mono (integrable_finsetSum s hg) (hi.const_mul M) fun t => ?_
  change (∑ i ∈ s, g i t) ≤ M * f t
  have h : (∑ i ∈ s, g i t) = ∑ _i ∈ s.filter (fun i => t ∈ Icc (l i) (r i)), f t := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : t ∈ Icc (l i) (r i) <;> simp [g,h]
  rw [h,Finset.sum_const,nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (hov t) (hpos t)

private theorem arc_scale (D : Finset ℕ) (c : ℕ → ℂ) (x : ℕ × ℕ) (m : ℕ) {h : ℝ}
    (hh : 0 ≤ h) :
    (m:ℝ) * (∫ t in Icc (-h) h, ‖trigPoly D c (m*(center x+t))‖^2) =
      ∫ t in Icc (shiftedCenter m x-h*m) (shiftedCenter m x+h*m), ‖trigPoly D c t‖^2 := by
  have hp (t : ℝ) : trigPoly D c (m*(center x+t)) =
      trigPoly D c (shiftedCenter m x + m*t) := by
    rw [← trigPoly_period D c (shiftedCenter m x + m*t) ⌊(m:ℝ)*center x⌋,
      add_right_comm,shiftedCenter,Int.fract_add_floor,mul_add]
  have hl : shiftedCenter m x - h*m ≤ shiftedCenter m x + h*m := by
    linarith only [mul_nonneg hh (Nat.cast_nonneg (α := ℝ) m)]
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (neg_le_self hh),
    integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hl]
  simp_rw [hp]
  rw [intervalIntegral.mul_integral_comp_add_mul (f := fun t => ‖trigPoly D c t‖^2),
    mul_neg,mul_comm (m:ℝ) h,← sub_eq_add_neg]

theorem local_arcs_integral (s : Finset (ℕ × ℕ)) (D : Finset ℕ) (c : ℕ → ℂ)
    (hc : ∀ n, ‖c n‖ ≤ 1) {h M W : ℝ} {m : ℕ} (hm : 0 < m) (hh : 0 ≤ h)
    (hM : 0 ≤ M) (hW : 1 ≤ W) (hr : h*m ≤ W)
    (hov : ∀ t : ℝ, ((s.filter fun x => t ∈ Icc (shiftedCenter m x-h*m)
      (shiftedCenter m x+h*m)).card : ℝ) ≤ M) :
    localMass s h (fun x t => trigPoly D c (m*(center x+t))) ≤ M*(10*W)*D.card/m := by
  let N := ⌈W⌉₊ + 1
  have hw₀ := zero_le_one.trans hW
  have hn : W+1 ≤ (N:ℝ) := by
    unfold N
    rw [Nat.cast_add,Nat.cast_one]
    exact add_le_add (Nat.le_ceil W) le_rfl
  have hn' : 2*(N:ℝ) ≤ 10*W := by
    unfold N
    rw [Nat.cast_add,Nat.cast_one]
    linarith only [Nat.ceil_lt_add_one hw₀,hW]
  have hsub (x : ℕ × ℕ) : Icc (shiftedCenter m x-h*m) (shiftedCenter m x+h*m) ⊆
      Icc (-(N:ℝ)) (N:ℝ) := by
    unfold shiftedCenter
    exact Icc_subset_Icc
      (by linarith only [hr,hn,Int.fract_nonneg ((m:ℝ)*center x)])
      (by linarith only [hr,hn,Int.fract_lt_one ((m:ℝ)*center x)])
  have hcount : (∑ d ∈ D, ‖c d‖^2) ≤ (D.card:ℝ) := by
    calc
      _ ≤ ∑ _d ∈ D, (1:ℝ) := Finset.sum_le_sum fun d _ => by
        simpa using pow_le_pow_left₀ (norm_nonneg (c d)) (hc d) 2
      _ = _ := by simp
  rw [le_div_iff₀ (Nat.cast_pos.mpr hm),mul_comm _ (m:ℝ),localMass,Finset.mul_sum]
  simp_rw [fun x => arc_scale D c x m hh]
  refine (arcs_overlap_integral s _ _ (fun t => ‖trigPoly D c t‖^2)
    ((trigPoly_cont D c).norm.pow 2) (fun _ => sq_nonneg _) hsub hov).trans ?_
  rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le
    (neg_le_self (Nat.cast_nonneg N)),local_parseval,mul_assoc M (10*W)]
  exact mul_le_mul_of_nonneg_left (mul_le_mul hn' hcount (by positivity) (by positivity)) hM

end ShellAnalysis.Paper2
