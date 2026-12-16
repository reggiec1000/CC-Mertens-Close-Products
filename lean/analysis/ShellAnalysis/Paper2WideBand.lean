import ShellAnalysis.Paper2WideFactors

/-! # Paper 2, §4. Energy of the factor band on a compact exponent range

For t ≤ α ≤ 1−t take σ=t/4, K=1/σ, β=t. One saving and one
threshold from Theorem 1 suffice for all α in that interval. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V07

theorem wide_band_energy (hBourgain : Bourgain) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ t/100 ∧ ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, t ≤ α → α ≤ 1-t → ∀ S : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) → sizes S X α δ →
    energy (products (band S X δ) (below S (X^((1:ℝ)/2+δ)))) ≤ X^(3*α-2*δ) := by
  let σ := t/4
  have hs : 0 < σ := by unfold σ; positivity
  have hs' : σ ≤ 1/8 := by unfold σ; linarith only [ht']
  have hk : 1+σ < 1/σ := by
    have hk₀ : 8 ≤ 1/σ := (le_div_iff₀ hs).mpr (by linarith only [hs'])
    linarith only [hs',hk₀]
  obtain ⟨η,ρ,he,hr,hp⟩ := product_sets hBourgain hs (by linarith only [hs']) hk ht
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hp
  let δ := min (t/100) (min (σ*η/20) (σ*ρ/20))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ t/100 := min_le_left _ _
  have hd₁ : δ ≤ 1/2 := by linarith only [hd',ht']
  have he' : δ ≤ σ*η/20 := (min_le_right _ _).trans (min_le_left _ _)
  have hr' : δ ≤ σ*ρ/20 := (min_le_right _ _).trans (min_le_right _ _)
  have hσ : σ = t/4 := rfl
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hs).eventually_ge_atTop N₀] with X hx hbase
  intro α ha ha' S hpos hclosed hsizes
  have hx₀ : 0 < X := zero_lt_one.trans_le hx
  let B := band S X δ
  let C := below S (X^((1:ℝ)/2+δ))
  let N : ℝ := B.card
  let H : ℝ := C.card
  have hN₀' : 0 ≤ N := Nat.cast_nonneg _
  have hH₀ : 0 ≤ H := Nat.cast_nonneg _
  have hsize (b : ℝ) (hb : 0 ≤ b) (hu : b ≤ 1/2+δ) :
      ((below S (X^b)).card:ℝ) ≤ X^(α/2+2*δ) := by
    have h1 := one_le_rpow hx hb
    have h2 : X^b ≤ X := (rpow_le_rpow_of_exponent_le hx (show b ≤ 1 by linarith)).trans_eq
      (rpow_one _)
    refine (hsizes _ h1 h2).trans ?_
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    apply rpow_le_rpow_of_exponent_le hx
    have hα := ht.trans_le ha
    linarith only [mul_le_mul_of_nonneg_right hu hα.le,
      mul_le_of_le_one_left hd.le (show α ≤ 1 by linarith only [ha',ht])]
  have hN : N ≤ X^(α/2+2*δ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (hsize (1/2) (by norm_num) (by linarith only [hd]))
  have hH : H ≤ X^(α/2+2*δ) := hsize _ (by positivity) le_rfl
  by_cases hnl : X^(α/2-6*δ) ≤ N
  case neg =>
    apply small_product_wide hx B C _ hd
    refine (mul_le_mul (le_of_not_ge hnl) hH hH₀ (by positivity)).trans_eq ?_
    rw [← rpow_add hx₀]
    congr 1
    ring
  by_cases hhl : X^(α/2-6*δ) ≤ H
  case neg =>
    apply small_product_wide hx B C _ hd
    refine (mul_le_mul hN (le_of_not_ge hhl) hH₀ (by positivity)).trans_eq ?_
    rw [← rpow_add hx₀]
    congr 1
    ring
  have hlow : σ ≤ α/2-6*δ := by linarith only [ha,hd',ht,hσ]
  have hnl' : X^σ ≤ N := (rpow_le_rpow_of_exponent_le hx hlow).trans hnl
  have hK : X ≤ N^(1/σ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hnl' (by positivity : (0:ℝ) ≤ 1/σ))
    rw [← rpow_mul hx₀.le,mul_one_div_cancel hs.ne',rpow_one]
  have hsmall : (α/2+2*δ)*σ ≤ σ :=
    mul_le_of_le_one_left hs.le (by linarith only [ha',hd',ht])
  have hB (n : ℕ) (hn : n ∈ B) : N^(1+σ) ≤ (n:ℝ) ∧ (n:ℝ) ≤ N^(1/σ) := by
    obtain ⟨hn',hl⟩ := mem_filter.mp hn
    refine ⟨?_,(hpos n (mem_filter.mp hn').1).2.trans hK⟩
    refine (rpow_le_rpow hN₀' hN (by positivity : (0:ℝ) ≤ 1+σ)).trans (le_trans ?_ hl.le)
    rw [← rpow_mul hx₀.le]
    apply rpow_le_rpow_of_exponent_le hx
    linarith only [ha',hd',ht,hσ,hsmall]
  have hC : N^σ ≤ H := by
    refine (rpow_le_rpow hN₀' hN hs.le).trans (le_trans ?_ hhl)
    rw [← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (hsmall.trans hlow)
  have hC' (n : ℕ) (hn : n ∈ C) : 1 ≤ n ∧ (n:ℝ) ≤ N^(1/σ) :=
    let h := hpos n (mem_filter.mp hn).1
    ⟨h.1,h.2.trans hK⟩
  have hη : X^(α/2+δ) ≤ N^((1:ℝ)+η) := by
    rw [rpow_add ((rpow_pos_of_pos hx₀ σ).trans_le hnl'),rpow_one]
    refine le_trans ?_ (mul_le_mul hnl (rpow_le_rpow (by positivity) hnl' he.le)
      (by positivity) hN₀')
    rw [← rpow_mul hx₀.le, ← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx (by linarith only [he',hd])
  have hmul (d : ℕ) (h1 : 1 ≤ d) (_ : (d:ℝ) ≤ N^(1/σ)) :
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^(1+η) * (d:ℝ)^(-t) :=
    (divisor_count_wide hx ha hclosed hsizes d h1).trans
      (mul_le_mul_of_nonneg_right hη (by positivity))
  have hbound := hN₀ N (hbase.trans hnl') B C rfl hB hC hC' hmul
  have hsave : N^(-ρ) ≤ (X^σ)^(-ρ) :=
    rpow_le_rpow_of_nonpos (by positivity) hnl' (by linarith only [hr])
  refine hbound.trans ((mul_le_mul (pow_le_pow_left₀ (mul_nonneg hN₀' hH₀)
    (mul_le_mul hN hH hH₀ (by positivity)) 3) hsave (by positivity) (by positivity)).trans ?_)
  rw [← rpow_add hx₀, ← rpow_mul_natCast hx₀.le, ← rpow_mul hx₀.le, ← rpow_add hx₀]
  apply rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith only [hr',hd]

end ShellAnalysis.Paper2
