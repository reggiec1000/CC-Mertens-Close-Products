import ShellAnalysis.Paper2PointData

/-! # Paper 2, §6. Size of the bilinear estimate

Write W = (X/Q)^α √Q. Up to subpower losses the squared bilinear
estimate is bounded by Q·(Q·(XP/Q)·T)^α, where T=max(1,X/Q²).
The extra factor P is absorbed uniformly for Q up to 3√X. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real V08 Finset

def pointScale (X Q α : ℝ) : ℝ := (X/Q)^α * √Q

variable {X Q P α E : ℝ}

theorem point_geometry (hx : 64 ≤ X) (hq : 1 ≤ Q) (hm : Q ≤ 3*√X) :
    Q ≤ X ∧ Q^2 ≤ 9*X ∧ max 1 (X/Q^2) ≤ 9*X/Q^2 := by
  have hx₀ : 0 < X := by linarith
  have hq₀ := zero_lt_one.trans_le hq
  have hs := pow_le_pow_left₀ hq₀.le hm 2
  rw [mul_pow,sq_sqrt hx₀.le] at hs
  have hs' : Q^2 ≤ 9*X := by linarith only [hs]
  exact ⟨le_of_sq_le_sq (hs'.trans (by nlinarith only [hx,hx₀])) hx₀.le,hs',
    max_le ((one_le_div (by positivity)).mpr hs')
      (div_le_div_of_nonneg_right (by linarith only [hx₀]) (by positivity))⟩

theorem point_scale_eq (hx : 0 < X) (hq : 0 < Q) (α : ℝ) :
    pointScale X Q α = X^α * Q^(1/2-α) := by
  rw [pointScale,Real.div_rpow hx.le hq.le,Real.rpow_sub hq,Real.sqrt_eq_rpow]
  ring

private theorem point_product (hx : 0 < X) (hp : 1 ≤ P) (hpe : P ≤ E)
    (ha : 0 < α) (ha' : α ≤ 1) (hq : 1 ≤ Q) (ht : max 1 (X/Q^2) ≤ 9*X/Q^2) :
    Q^α * (X*P/Q)^α * (max 1 (X/Q^2))^α ≤ 9*E*((X/Q)^α)^2 := by
  have hq₀ := zero_lt_one.trans_le hq
  have hp₀ := zero_lt_one.trans_le hp
  have h₁ : Q*(X*P/Q)*max 1 (X/Q^2) ≤ 9*P*(X/Q)^2 := by
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ Q*(X*P/Q))).trans_eq ?_
    field_simp
  have h₂ : (9*P)^α ≤ 9*E := by
    refine (rpow_le_rpow_of_exponent_le (by linarith only [hp] : 1 ≤ 9*P) ha').trans ?_
    rw [rpow_one]
    exact mul_le_mul_of_nonneg_left hpe (by norm_num)
  rw [← Real.mul_rpow hq₀.le (by positivity),← Real.mul_rpow (by positivity) (by positivity)]
  refine (rpow_le_rpow (by positivity) h₁ ha.le).trans ?_
  rw [Real.mul_rpow (by positivity) (by positivity),sq (X/Q),
    Real.mul_rpow (by positivity : 0 ≤ X/Q) (by positivity : 0 ≤ X/Q),sq]
  exact mul_le_mul_of_nonneg_right h₂ (by positivity)

theorem point_bilinear_budget (hi : LocalInputs X P α E) (hq : 1 ≤ Q)
    (hmax : Q ≤ 3*√X) (hl : 1+log X ≤ E)
    {D M : Finset ℕ} (hd : D ⊆ smoothNumbers Q P) (hm : M ⊆ smoothNumbers (X*P/Q) P) :
    D.card * ((M.card:ℝ) * (100*Q*(1+log Q)*(1000*E^6*(max 1 (X/Q^2))^α))) ≤
      (1000*E^5*pointScale X Q α)^2 := by
  obtain ⟨hx,hp,ha,ha',he,hpe,hex,_,hψ,_⟩ := hi
  have hx₀ : 0 < X := by linarith only [hx]
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hq₀ := zero_lt_one.trans_le hq
  have hp₀ := zero_lt_one.trans_le hp
  have he₀ := zero_lt_one.trans_le he
  obtain ⟨hqx,_,ht⟩ := point_geometry hx hq hmax
  have hpe' : P ≤ E := by linarith only [hpe]
  have hdx : Q ≤ X^2 := hqx.trans (by rw [sq]; exact le_mul_of_one_le_right hx₀.le hx₁)
  have hmx : X*P/Q ≤ X^2 := by
    rw [sq]
    exact (div_le_self (by positivity) hq).trans (mul_le_mul_of_nonneg_left
      (hpe'.trans hex) hx₀.le)
  have hd₁ := (Nat.cast_le.mpr (card_le_card hd)).trans (hψ Q hq₀ hdx)
  have hm₁ := (Nat.cast_le.mpr (card_le_card hm)).trans (hψ _ (by positivity) hmx)
  have hlog : 1+log Q ≤ E := (add_le_add_right (log_le_log hq₀ hqx) _).trans hl
  have hlog₀ := log_nonneg hq
  have hp' := point_product hx₀ hp hpe' ha ha' hq ht
  calc
    _ ≤ Q^α*E * ((X*P/Q)^α*E * (100*Q*E*(1000*E^6*(max 1 (X/Q^2))^α))) := by
      gcongr
    _ = 100000*E^9*Q * (Q^α*(X*P/Q)^α*(max 1 (X/Q^2))^α) := by ring
    _ ≤ 100000*E^9*Q * (9*E*((X/Q)^α)^2) :=
      mul_le_mul_of_nonneg_left hp' (by positivity)
    _ = 900000*(E^5*pointScale X Q α)^2 := by
      rw [pointScale,mul_pow,mul_pow,sq_sqrt hq₀.le]
      ring
    _ ≤ _ := by
      rw [mul_assoc (1000:ℝ),mul_pow (1000:ℝ)]
      exact mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end ShellAnalysis.Paper2
