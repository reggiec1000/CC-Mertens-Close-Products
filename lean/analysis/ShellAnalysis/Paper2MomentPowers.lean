import ShellAnalysis.Paper2Point

/-! # Paper 2, §7. Scalar bound for a dyadic pair

The coefficient of log R after taking A ≤ R is twice the expression
inside the positive part. The factor 8 in the upper cutoff for R and
the factor 2 in the lower cutoff cost only a fixed constant. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter

def momentWeight (X k p δ Ψ R : ℝ) :=
  (Ψ * (R/2)^(-(k-2)/(2*k)) * X^δ)^(p-2)

def momentLoss (k p : ℝ) :=
  max 0 (1/k-(p-2)*(k-2)/(4*k))

private theorem moment_log_pair {k p X A R : ℝ} (hk : 2 < k) (hx : 0 < X)
    (ha : 1 ≤ A) (har : A ≤ R) (hr : R ≤ 8*√X) :
    (1-(1-1/k))*(log A+log R) + (p-2)*(-(k-2)/(2*k))*log R ≤
      momentLoss k p*log X + 2*momentLoss k p*log 8 := by
  have hk₀ : 0 < k := by linarith only [hk]
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le har
  have hR := log_le_log hr₀ hr
  rw [log_mul (by norm_num) (by positivity),sqrt_eq_rpow,log_rpow hx] at hR
  have hL : 0 ≤ momentLoss k p := le_max_left _ _
  have hc : 2*(1/k)+(p-2)*(-(k-2)/(2*k)) ≤ 2*momentLoss k p := by
    unfold momentLoss
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num : (0:ℝ) ≤ 2))
    apply le_of_eq
    field_simp
    ring
  linarith only [mul_le_mul_of_nonneg_right hc (log_nonneg (ha.trans har)),
    mul_le_mul_of_nonneg_left hR hL,
    mul_le_mul_of_nonneg_left (log_le_log ha₀ har) (by positivity : 0 ≤ 1/k)]

theorem moment_budget {k p ε : ℝ} (hk : 2 < k) (hp : 2 ≤ p) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ X : ℝ in atTop, ∀ Ψ : ℝ, X^((1-1/k)-δ) ≤ Ψ →
      ∀ A R : ℝ, 1 ≤ A → A ≤ R → R ≤ 8*Real.sqrt X →
      2*X^δ * (momentWeight X k p δ Ψ R * (X^(2*(1-1/k)-1+δ)*(A*R)^(1-(1-1/k)))) ≤
        Ψ^p / X * X^(momentLoss k p+ε) := by
  let δ := (ε/2)/(p+2)
  have hp₀ : 0 < p+2 := by linarith only [hp]
  have hd : 0 < δ := div_pos (half_pos he) hp₀
  have hδ : δ*(p+2) = ε/2 := div_mul_cancel₀ _ hp₀.ne'
  let C := log 2 - (p-2)*(-(k-2)/(2*k))*log 2 + 2*momentLoss k p*log 8
  refine ⟨δ,hd,?_⟩
  filter_upwards [eventually_gt_atTop (0:ℝ),
    tendsto_log_atTop.eventually_ge_atTop (C/(ε/2))] with X hx hC
  intro Ψ hΨ A R ha har hr
  have hψ := (rpow_pos_of_pos hx _).trans_le hΨ
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le har
  have hlow := log_le_log (rpow_pos_of_pos hx _) hΨ
  rw [log_rpow hx] at hlow
  have hsmall := (div_le_iff₀ (half_pos he)).mp hC
  unfold C at hsmall
  unfold momentWeight
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  repeat' first | rw [log_mul (by positivity) (by positivity)]
                | rw [log_div (by positivity) (by positivity)]
                | rw [log_rpow (by positivity)]
  linarith only [hlow,hsmall,moment_log_pair (p := p) hk hx ha har hr,
    congrArg (fun z : ℝ => z * log X) hδ]

end ShellAnalysis.Paper2
