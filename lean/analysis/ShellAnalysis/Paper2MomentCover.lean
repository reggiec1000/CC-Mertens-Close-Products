import ShellAnalysis.Paper2MomentCoverDirichlet

/-! # Paper 2, §7. A finite dyadic cover of the unit interval

Each denominator q and height Q is rounded up to a power of two.
The same rounding convention handles exact powers at both ends.
Only the translated center at the right endpoint needs j = 1. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset

private def momentBin (y : ℝ) : ℕ := ⌈log y / log 2⌉₊
private def momentDyadic (y : ℝ) := (2:ℝ)^(momentBin y)

private theorem moment_bin_mono {y z : ℝ} (hy : 0 < y) (hyz : y ≤ z) :
    momentBin y ≤ momentBin z :=
  Nat.ceil_mono (div_le_div_of_nonneg_right (log_le_log hy hyz)
    (log_pos (by norm_num : (1:ℝ) < 2)).le)

private theorem moment_dyadic {y : ℝ} (hy : 1 ≤ y) :
    y ≤ momentDyadic y ∧ momentDyadic y < 2*y := by
  have hy₀ := zero_lt_one.trans_le hy
  have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
  have h₀ : 0 < (2:ℝ)^(momentBin y) := by positivity
  unfold momentDyadic
  constructor
  · rw [← log_le_log_iff hy₀ h₀,log_pow]
    exact (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  · rw [← log_lt_log_iff h₀ (by positivity),log_pow,log_mul (by norm_num) hy₀.ne']
    have hc : (momentBin y:ℝ) < log y/log 2 + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (log_nonneg hy) h₂.le)
    have hm := mul_lt_mul_of_pos_right hc h₂
    rw [add_mul,div_mul_cancel₀ _ h₂.ne'] at hm
    linarith only [hm]

private def momentGrid (X : ℝ) : Finset (ℝ × ℝ) :=
  let r := range (momentBin X+1)
  ((r ×ˢ r).image (fun z => ((2:ℝ)^z.1,(2:ℝ)^z.2))).filter
    (fun z => 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 8*√X)

private theorem moment_grid_card {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ((momentGrid X).card:ℝ) ≤ X^δ := by
  let C := 1/log 2 + 2
  have h := (isLittleO_log_rpow_rpow_atTop 2 hδ).const_mul_left (C^2)
  filter_upwards [eventually_gt_atTop (0:ℝ),tendsto_log_atTop.eventually_ge_atTop 1,
    h.eventuallyLE] with X hx hl hX
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (Real.rpow_pos_of_pos hx _).le] at hX
  have hsmall := (le_abs_self _).trans hX
  rw [Real.rpow_two,← mul_pow] at hsmall
  have hcard : (momentGrid X).card ≤ (momentBin X+1)^2 := by
    unfold momentGrid
    dsimp only
    refine (card_filter_le _ _).trans (card_image_le.trans_eq ?_)
    rw [card_product,card_range,sq]
  have hb : ((momentBin X+1:ℕ):ℝ) ≤ C * log X := by
    have h₂ := log_pos (by norm_num : (1:ℝ) < 2)
    have hc : (momentBin X:ℝ) ≤ log X/log 2+1 :=
      (Nat.ceil_lt_add_one (div_nonneg (zero_le_one.trans hl) h₂.le)).le
    rw [Nat.cast_add,Nat.cast_one]
    unfold C
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    linarith only [hl,hc]
  refine le_trans ?_ hsmall
  have h' := Nat.cast_le (α := ℝ) |>.mpr hcard
  rw [Nat.cast_pow] at h'
  exact h'.trans (pow_le_pow_left₀ (by positivity) hb _)

theorem moment_cover {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ X : ℝ in atTop, ∃ S : Finset (ℝ × ℝ), (S.card:ℝ) ≤ X^δ ∧
      (∀ z ∈ S, 1 ≤ z.1 ∧ z.1 ≤ z.2 ∧ z.2 ≤ 8*√X) ∧
      ∀ t ∈ Set.Icc (0:ℝ) 1, ∃ z ∈ S, ∃ x ∈ arcSet z.1, ∃ j ∈ Finset.range 2,
        ∃ ξ : ℝ, t = center x + ξ + (j:ℝ) ∧ |ξ| ≤ 2*z.2/(z.1*X) ∧
          z.2/2 < (x.1:ℝ)*(1+X*|ξ|) ∧ (x.1:ℝ)*(1+X*|ξ|) ≤ 3*√X := by
  filter_upwards [moment_grid_card hδ,eventually_ge_atTop (9:ℝ)] with X hc hx
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have hs := Real.sqrt_pos.mpr hx₀
  have hbig : 3*√X ≤ X := by
    apply le_of_sq_le_sq _ hx₀.le
    rw [mul_pow,Real.sq_sqrt hx₀.le]
    linarith only [mul_le_mul_of_nonneg_right hx hx₀.le]
  refine ⟨momentGrid X,hc,(fun _ h => (mem_filter.mp h).2),?_⟩
  intro t ht
  obtain ⟨x,hxq,hlt,hcop,j,hj,ξ,he,hmax⟩ := moment_dirichlet hx₁ ht
  let q := (x.1:ℝ)
  let Q := q*(1+X*|ξ|)
  let A := momentDyadic q
  let R := momentDyadic Q
  have hq : 1 ≤ q := Nat.one_le_cast.mpr hxq
  have hq₀ := zero_lt_one.trans_le hq
  have hqQ : q ≤ Q := le_mul_of_one_le_right hq₀.le
    (le_add_of_nonneg_right (by positivity))
  have hQ := hq.trans hqQ
  have hQX : Q ≤ X := hmax.trans hbig
  obtain ⟨hA,hA'⟩ := moment_dyadic hq
  obtain ⟨hR,hR'⟩ := moment_dyadic hQ
  have hAR : A ≤ R := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (moment_bin_mono hq₀ hqQ)
  have hax := moment_bin_mono hq₀ (hqQ.trans hQX)
  have hrx := moment_bin_mono (zero_lt_one.trans_le hQ) hQX
  have hr : R ≤ 8*√X := by
    change Q ≤ 3*√X at hmax
    unfold R
    linarith only [hR',hmax,hs]
  have hm : (A,R) ∈ momentGrid X := by
    refine mem_filter.mpr ⟨mem_image.mpr ⟨(momentBin q,momentBin Q),
      mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hax),
        mem_range.mpr (Nat.lt_succ_of_le hrx)⟩,rfl⟩,hq.trans hA,hAR,hr⟩
  refine ⟨(A,R),hm,x,mem_arcSet.mpr ⟨?_,hA,hlt,hcop⟩,j,hj,ξ,he,?_,?_,hmax⟩
  · change momentDyadic q / 2 < q
    linarith only [hA']
  · change |ξ| ≤ 2*momentDyadic Q/(momentDyadic q*X)
    rw [le_div_iff₀ (mul_pos (hq₀.trans_le hA) hx₀)]
    unfold Q at hR ⊢
    linarith only [hR,hq₀,mul_le_mul_of_nonneg_right hA'.le
      (mul_nonneg hx₀.le (abs_nonneg ξ))]
  · change momentDyadic Q / 2 < Q
    linarith only [hR']

end ShellAnalysis.Paper2
