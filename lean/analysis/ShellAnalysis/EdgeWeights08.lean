import ShellAnalysis.SharpTail08

/-! # Paper 1, §6.3. Optimal weights for one rounded profile

The variance bound uses left endpoints. A zero threshold contributes
zero weight, so no division by a vanishing threshold is needed. -/
noncomputable section
namespace ShellAnalysis.V08
open Real Finset

variable {n : ℕ} {w D c : Fin n → ℝ}

private theorem profile_cauchy (hD : ∀ i, 0 < D i) :
    (∑ i, c i)^2 ≤ (∑ i, exp (w i)*c i^2 / D i) * ∑ i, exp (-w i)*D i := by
  let t (i : Fin n) := √(exp (-w i)*D i)
  have ht (i) : 0 < t i := sqrt_pos.mpr (mul_pos (exp_pos _) (hD i))
  have he (i) : t i ^ 2 = exp (-w i)*D i :=
    sq_sqrt (mul_pos (exp_pos _) (hD i)).le
  have hx (i) : (c i / t i)^2 = exp (w i)*c i^2/D i := by
    rw [div_pow, he, exp_neg]
    field_simp
  have h := sum_mul_sq_le_sq_mul_sq univ (fun i => c i / t i) t
  simpa only [div_mul_cancel₀ _ (ht _).ne', hx, he] using h

theorem profile_weights {ρ K v : ℝ} (hp : 0 < ρ) (hp' : ρ ≤ 1/2) (hv : 0 < v)
    (hw : ∀ i, w i ∈ Set.Icc 0 K) (hD : ∀ i, 0 < D i)
    (hc : 2-2*ρ ≤ ∑ i, c i) (hvar : (∑ i, exp (-w i)*D i) ≤ exp ρ*v) :
    ∃ (Q : ℝ) (a : Fin n → ℝ), 0 < Q ∧ log (4/v)-5*ρ ≤ log Q ∧
      (∀ i, a i = exp (w i)*c i^2/(D i*Q)) ∧ (∀ i, 0 ≤ a i) ∧
      (∑ i, a i) = 1 ∧ (∑ i, a i*w i) ∈ Set.Icc 0 K := by
  let Q := ∑ i, exp (w i)*c i^2 / D i
  have hQ : 0 ≤ Q := sum_nonneg fun i _ => div_nonneg
    (mul_nonneg (exp_pos _).le (sq_nonneg _)) (hD i).le
  have hsq : 4*(1-ρ)^2 ≤ Q*(exp ρ*v) := by
    rw [show (4:ℝ)*(1-ρ)^2 = (2-2*ρ)^2 by ring]
    exact (pow_le_pow_left₀ (by linarith) hc 2).trans
      ((profile_cauchy (w := w) hD).trans (mul_le_mul_of_nonneg_left hvar hQ))
  have hρ : 0 < 1-ρ := by linarith
  have hq : 0 < Q := pos_of_mul_pos_left
    ((by positivity : 0 < 4*(1-ρ)^2).trans_le hsq) (by positivity)
  have hlog : log (4/v)-5*ρ ≤ log Q := by
    have h := log_le_log (by positivity) hsq
    rw [log_mul (by norm_num) (by positivity), log_pow, Nat.cast_ofNat,
      log_mul hq.ne' (by positivity), log_mul (exp_pos _).ne' hv.ne', log_exp] at h
    have ht := log_le_sub_one_of_pos (inv_pos.mpr hρ)
    rw [log_inv] at ht
    have hi : (1-ρ)⁻¹ ≤ 1+2*ρ := by
      rw [inv_eq_one_div,div_le_iff₀ hρ]
      nlinarith
    rw [log_div (by norm_num) hv.ne']
    linarith
  let a (i : Fin n) := exp (w i)*c i^2 / (D i*Q)
  have ha (i) : 0 ≤ a i := div_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
    (mul_pos (hD i) hq).le
  have hsum : ∑ i, a i = 1 := by
    simp only [a, ← div_div, ← sum_div]
    exact div_self hq.ne'
  refine ⟨Q,a,hq,hlog,fun _ => rfl,ha,hsum,?_,?_⟩
  · exact sum_nonneg fun i _ => mul_nonneg (ha i) (hw i).1
  · exact (sum_le_sum (s := univ) fun i _ => mul_le_mul_of_nonneg_left (hw i).2 (ha i)).trans_eq
      (by rw [← sum_mul,hsum,one_mul])

end ShellAnalysis.V08
