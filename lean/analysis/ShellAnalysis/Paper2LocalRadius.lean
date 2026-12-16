import ShellAnalysis.Paper2LocalData

/-! # Paper 2, §5. Radius and elementary arc geometry

The radius after dilation by gu is controlled together with the
multiplicity factor in the reduced-center overlap estimate. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset

theorem local_radius {X A B R P : ℝ} {g u : ℕ} (hx : 0 < X) (ha : 1 ≤ A)
    (hr : A ≤ R) (hb : B = X/(A*R)) (hp : 1 ≤ P) (hg : 0 < g)
    (hga : (g:ℝ) ≤ A) (hu : (u:ℝ) ≤ (P+64)*B) :
    let h := 2*R/(A*X)
    h*((g*u:ℕ):ℝ) ≤ 2*(P+64) ∧
    (g:ℝ)*(1+2*(h*((g*u:ℕ):ℝ))*(A/g)^2) ≤ (g:ℝ)*(5*(P+64)) := by
  intro h
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have hp₀ := zero_lt_one.trans_le hp
  have hg₁ : 1 ≤ (g:ℝ) := Nat.one_le_cast.mpr hg
  have hg₀ := zero_lt_one.trans_le hg₁
  have h₀ : 0 ≤ h := by unfold h; positivity
  have hu' : h*((g*u:ℕ):ℝ) ≤ 2*(P+64)*(g:ℝ)/A^2 := by
    rw [Nat.cast_mul]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hg₀.le) h₀).trans_eq ?_
    rw [hb]
    unfold h
    field_simp
  constructor
  · refine hu'.trans ((div_le_iff₀ (by positivity)).mpr ?_)
    exact mul_le_mul_of_nonneg_left (hga.trans (by rw [sq]; exact le_mul_of_one_le_right ha₀.le ha)) (by positivity)
  · apply mul_le_mul_of_nonneg_left _ hg₀.le
    have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hu'
      (by norm_num : (0:ℝ) ≤ 2)) (sq_nonneg (A/(g:ℝ)))
    rw [show 2*(2*(P+64)*(g:ℝ)/A^2)*(A/g)^2 = 4*(P+64)/g by field_simp; norm_num] at hscale
    linarith only [hscale,div_le_self (by positivity : 0 ≤ 4*(P+64)) hg₁,hp]

private theorem local_arc_card {A : ℝ} (ha : 1 ≤ A) :
    ((arcSet A).card:ℝ) ≤ 4*A^2 := by
  have ha₀ := zero_le_one.trans ha
  have hc : (arcSet A).card ≤ (⌊A⌋₊+1)*(⌊A⌋₊+1) := by
    unfold arcSet
    refine (card_filter_le _ _).trans_eq ?_
    rw [card_product,card_range]
  have hc' := Nat.cast_le (α := ℝ) |>.mpr hc
  rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,← sq] at hc'
  have hm : (⌊A⌋₊:ℝ)+1 ≤ 2*A := by linarith only [Nat.floor_le ha₀,ha]
  exact hc'.trans ((pow_le_pow_left₀ (by positivity) hm 2).trans_eq (by ring))

theorem local_geometry {X A R : ℝ} (hx : 64 ≤ X) (ha : 1 ≤ A)
    (hr : A ≤ R) (hrx : R ≤ 8*Real.sqrt X) :
    A ≤ X ∧ 1/64 ≤ X/(A*R) ∧ X/(A*R) ≤ X ∧ A*R ≤ X^2 ∧
    ((arcSet A).card:ℝ)*(2*(2*R/(A*X))) ≤ 16/(X/(A*R)) := by
  have hx₀ : 0 < X := by linarith only [hx]
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have h1 : 1 ≤ A*R := one_le_mul_of_one_le_of_one_le ha (ha.trans hr)
  have h2 : R^2 ≤ 64*X := by
    have h := pow_le_pow_left₀ hr₀.le hrx 2
    rw [mul_pow,Real.sq_sqrt hx₀.le] at h
    linarith only [h]
  have h3 : R^2 ≤ X^2 := by linarith only [h2,mul_le_mul_of_nonneg_right hx hx₀.le]
  have h4 : A*R ≤ R^2 := by rw [sq]; exact mul_le_mul_of_nonneg_right hr hr₀.le
  refine ⟨hr.trans (le_of_sq_le_sq h3 hx₀.le),?_,div_le_self hx₀.le h1,h4.trans h3,?_⟩
  · rw [le_div_iff₀ (by positivity)]
    linarith only [h4,h2]
  · refine (mul_le_mul_of_nonneg_right (local_arc_card ha) (by positivity :
        0 ≤ 2*(2*R/(A*X)))).trans_eq ?_
    field_simp
    norm_num

end ShellAnalysis.Paper2
