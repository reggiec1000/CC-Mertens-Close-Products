import ShellAnalysis.Paper2PointPowers

/-! # Paper 2, §6. Small terms and summation over the groups

For Q ≤ P the full sum is bounded trivially. For larger Q this
argument only treats the short initial segment. The same scale
then controls every bilinear group. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real V08

variable {X P E α Q : ℝ}

private theorem point_scale_majorize (hx : 0 < X) (hq : 1 ≤ Q)
    (ha : 0 < α) (ha' : α ≤ 1) {U C : ℝ} (hu : 0 < U) (hc : 1 ≤ C)
    (hl : U ≤ C * (X/Q)) : U^α ≤ C * pointScale X Q α := by
  have hq₀ := zero_lt_one.trans_le hq
  have hc₀ := zero_lt_one.trans_le hc
  have hsq : 1 ≤ √Q := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt hq₀.le,one_pow]
    exact hq
  refine (rpow_le_rpow hu.le hl ha.le).trans ?_
  rw [Real.mul_rpow hc₀.le (by positivity),pointScale]
  exact mul_le_mul ((rpow_le_rpow_of_exponent_le hc ha').trans_eq (rpow_one _))
    (le_mul_of_one_le_right (by positivity) hsq) (by positivity) hc₀.le

theorem point_small (hi : LocalInputs X P α E) (hq : 1 ≤ Q) (hsmall : Q ≤ P) :
    (psi X P:ℝ) ≤ 1000000*E^20*pointScale X Q α := by
  obtain ⟨hx,_,ha,ha',he,hpe,_,_,hψ,_⟩ := hi
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hq₀ := zero_lt_one.trans_le hq
  have he₀ := zero_lt_one.trans_le he
  have h₁ := hψ X hx₀ (by rw [sq]; exact le_mul_of_one_le_right hx₀.le hx₁)
  have h₂ : X ≤ E * (X/Q) := by
    calc
      _ = Q * (X/Q) := (mul_div_cancel₀ _ hq₀.ne').symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hsmall,hpe]) (by positivity)
  have hs : 0 ≤ pointScale X Q α := by unfold pointScale; positivity
  refine h₁.trans ((mul_le_mul_of_nonneg_right
    (point_scale_majorize hx₀ hq ha ha' hx₀ he h₂) he₀.le).trans ?_)
  rw [mul_right_comm,← sq]
  exact mul_le_mul_of_nonneg_right ((pow_le_pow_right₀ he (by decide : 2 ≤ 20)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))) hs

theorem point_add_groups (hi : LocalInputs X P α E) (hq : 1 ≤ Q)
    (hm : Q ≤ 3*√X) (hl : 1+log X ≤ E) :
    (psi Q P:ℝ) + (P+1)*(2*log X+2)*(1000*E^5*pointScale X Q α) ≤
      1000000*E^20*pointScale X Q α := by
  obtain ⟨hx,hp,ha,ha',he,hpe,_,_,hψ,_⟩ := hi
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hq₀ := zero_lt_one.trans_le hq
  have he₀ := zero_lt_one.trans_le he
  have hs : 0 ≤ pointScale X Q α := by unfold pointScale; positivity
  obtain ⟨hqx,hq₂,_⟩ := point_geometry hx hq hm
  have hu : Q ≤ 9 * (X/Q) := by
    rw [← mul_div_assoc,le_div_iff₀ hq₀,← sq]
    exact hq₂
  have hsmall := hψ Q hq₀ (hqx.trans (by rw [sq]; exact le_mul_of_one_le_right hx₀.le hx₁))
  have hg : (P+1)*(2*log X+2) ≤ E*(2*E) :=
    mul_le_mul (by linarith only [hpe]) (by linarith only [hl])
      (by linarith only [log_nonneg hx₁]) he₀.le
  have hc : 9*E + 2000*E^7 ≤ 1000000*E^20 := by
    have h₁ := pow_le_pow_right₀ he (show 1 ≤ 20 by decide)
    rw [pow_one] at h₁
    linarith only [h₁,pow_le_pow_right₀ he (show 7 ≤ 20 by decide),pow_nonneg he₀.le 20]
  refine (add_le_add (hsmall.trans (mul_le_mul_of_nonneg_right
    (point_scale_majorize hx₀ hq ha ha' hq₀ (by norm_num : (1:ℝ) ≤ 9) hu) he₀.le))
    (mul_le_mul_of_nonneg_right hg (by positivity :
      0 ≤ 1000*E^5*pointScale X Q α))).trans ?_
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_right hc hs)

end ShellAnalysis.Paper2
