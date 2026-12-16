import ShellAnalysis.JointData08

/-! # Paper 1, §6.2. Uniform variance tolerance in the mixed moment

Choose a common lower bound for the fixed positive variances. It controls
both the additive errors in the measured variances and the normalization
of the residue estimate, independently of the orders and the height.
-/
namespace ShellAnalysis.V08
open Real Filter Finset

private theorem variance_floor {n : ℕ} {D : Fin n → ℝ} (hD : ∀ i, 0 < D i) :
    ∃ d : ℝ, 0 < d ∧ ∀ i, d ≤ D i := by
  have aux (s : Finset (Fin n)) : ∃ d : ℝ, 0 < d ∧ ∀ i ∈ s, d ≤ D i := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1,zero_lt_one,by simp⟩
    | @insert i s _ ih =>
      obtain ⟨d,hd,hle⟩ := ih
      refine ⟨min d (D i),lt_min hd (hD i),?_⟩
      intro j hj
      rcases mem_insert.mp hj with rfl|h
      · exact min_le_right _ _
      · exact (min_le_left _ _).trans (hle j h)
  obtain ⟨d,hd,hle⟩ := aux univ
  exact ⟨d,hd,fun i => hle i (mem_univ i)⟩

theorem joint_variance {n : ℕ} {D : Fin n → ℝ} {B A ρ : ℝ}
    (hD : ∀ i, 0 < D i) (hB : 0 < B) (hA : 0 < A) (hp : 0 < ρ) :
    ∃ δ M : ℝ, 0 < δ ∧ 0 < M ∧ ∀ᶠ m : ℝ in atTop,
      ∀ (J : ℝ) (r : Fin n → ℕ) (V : Fin n → ℝ),
        log m ≤ J → (∑ i, (r i:ℝ)) ≤ 2*m → (∀ i, 0 ≤ V i) →
        (∀ i, |log m * V i - D i| ≤ δ) →
        A * ((∏ i, V i^(r i)) + (B^2)^(∑ i, r i) * (1/(M*J))^(∑ i, r i)) ≤
          exp (ρ*m) * ∏ i, (D i/log m)^(r i) := by
  obtain ⟨d,hd,hd'⟩ := variance_floor hD
  let M := B^2/d
  let δ := d*(ρ/4)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨δ,M,by unfold δ; positivity,hM,?_⟩
  filter_upwards [eventually_gt_atTop (1:ℝ),eventually_ge_atTop (2*log (2*A)/ρ)] with m hm hc
  intro J r V hJ hr hV hv
  have hU := log_pos hm
  have hj := hU.trans_le hJ
  have hcost : 2*A ≤ exp (ρ*m/2) := by
    apply (log_le_iff_le_exp (by positivity)).mp
    linarith only [(div_le_iff₀ hp).mp hc]
  let P := ∏ i, (D i/log m)^(r i)
  have hP : 0 ≤ P := prod_nonneg fun i _ => pow_nonneg (div_pos (hD i) hU).le _
  have hprod (W : Fin n → ℝ) (hw : ∀ i, 0 ≤ W i)
      (hu : ∀ i, W i ≤ exp (ρ/4)*(D i/log m)) :
      (∏ i, W i^(r i)) ≤ exp (ρ*m/2) * P := by
    calc
      _ ≤ ∏ i, (exp (ρ/4)*(D i/log m))^(r i) :=
        prod_le_prod₀ (fun i _ => pow_nonneg (hw i) _)
          (fun i _ => pow_le_pow_left₀ (hw i) (hu i) _)
      _ = exp ((∑ i, (r i:ℝ))*(ρ/4)) * P := by
        simp_rw [mul_pow]
        rw [prod_mul_distrib,prod_pow_eq_pow_sum,← exp_natCast_mul,Nat.cast_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_right (exp_le_exp.mpr (by
        linarith only [mul_le_mul_of_nonneg_right hr hp.le])) hP
  have hdiag : (∏ i, V i^(r i)) ≤ exp (ρ*m/2) * P := by
    refine hprod V hV ?_
    intro i
    rw [← mul_div_assoc,le_div_iff₀ hU]
    have h := (abs_le.mp (hv i)).2
    unfold δ at h
    linarith only [h,mul_le_mul_of_nonneg_right (hd' i) hp.le,
      mul_le_mul_of_nonneg_right (add_one_le_exp (ρ/4)) (hD i).le]
  have hoff : (B^2)^(∑ i, r i) * (1/(M*J))^(∑ i, r i) ≤ exp (ρ*m/2) * P := by
    rw [← mul_pow, ← prod_pow_eq_pow_sum]
    refine hprod (fun _ => B^2 * (1/(M*J))) (fun _ => by positivity) ?_
    intro i
    have he : B^2 * (1/(M*J)) = d/J := by unfold M; field_simp
    rw [he]
    exact (div_le_div₀ (hD i).le (hd' i) hU hJ).trans
      (le_mul_of_one_le_left (div_pos (hD i) hU).le (one_le_exp_iff.mpr (by positivity)))
  calc
    _ ≤ A * (exp (ρ*m/2)*P + exp (ρ*m/2)*P) :=
      mul_le_mul_of_nonneg_left (add_le_add hdiag hoff) hA.le
    _ = 2*A * (exp (ρ*m/2)*P) := by ring
    _ ≤ exp (ρ*m/2) * (exp (ρ*m/2)*P) :=
      mul_le_mul_of_nonneg_right hcost (mul_nonneg (exp_pos _).le hP)
    _ = _ := by rw [← mul_assoc,← exp_add,add_halves]

end ShellAnalysis.V08
