import ShellAnalysis.Paper2WideBand

/-! # Paper 2, Theorem 2 for every exponent strictly between zero and one

The uniform statement first fixes the distance t from both endpoints.
In particular, the threshold and saving are fixed before α and the
sets are chosen. The fixed-exponent statement uses the paper's
square-root notation. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V07

theorem divisor_closed_uniform (hBourgain : Bourgain) {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1/2) :
  ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, t ≤ α → α ≤ 1-t → ∀ S A : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) →
    (∀ U : ℝ, 1 ≤ U → U ≤ X →
      ((S.filter fun n : ℕ => (n:ℝ) ≤ U).card : ℝ) ≤ U^α * X^η) →
    A ⊆ S →
    (∀ n ∈ A, X^(1/2:ℝ) < (n:ℝ) → ∃ d : ℕ, d ∣ n ∧
      X^((1:ℝ)/2-η) < (d:ℝ) ∧ (d:ℝ) ≤ X^(1/2:ℝ)) →
    V07.energy A ≤ X ^ (3*α-ρ) := by
  obtain ⟨δ,hd,hd',hband⟩ := wide_band_energy hBourgain ht ht'
  refine ⟨δ,δ,hd,hd,?_⟩
  filter_upwards [hband, eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop 5] with X hb hx h5
  intro α ha ha' S A hpos hclosed hsize hA hdiv
  have hx₀ := zero_lt_one.trans_le hx
  have hs : sizes S X α δ := hsize
  have hAc : (A.card:ℝ) ≤ X^(α+δ) := by
    have hsub : A ⊆ below S X :=
      fun n hn => mem_filter.mpr ⟨hA hn,(hpos n (hA hn)).2⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hs X hx le_rfl).trans_eq ?_)
    rw [rpow_add hx₀]
  have hsmall : ((A \ upperPart A X).card:ℝ) ≤ X^(α/2+δ) := by
    have hsub : A \ upperPart A X ⊆ below S (X^(1/2:ℝ)) := by
      intro n hn
      obtain ⟨hn,hu⟩ := mem_sdiff.mp hn
      exact mem_filter.mpr ⟨hA hn,le_of_not_gt fun ht => hu (mem_filter.mpr ⟨hn,ht⟩)⟩
    refine (Nat.cast_le.mpr (card_le_card hsub)).trans ((hs _
      (one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/2))
      ((rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _))).trans_eq ?_)
    rw [← rpow_mul hx₀.le, ← rpow_add hx₀, show ((1:ℝ)/2)*α = α/2 by ring]
  have hlarge := (energy_mono (product_cover hx hpos hclosed hA hdiv)).trans
    (hb α ha ha' S hpos hclosed hs)
  have herr : X^(α/2+δ) * (X^(α+δ))^2 ≤ X^(3*α-2*δ) := by
    rw [← rpow_mul_natCast hx₀.le, ← rpow_add hx₀]
    apply rpow_le_rpow_of_exponent_le hx
    push_cast
    linarith only [hd',ha,ht]
  have hle := (mul_le_mul hsmall (pow_le_pow_left₀ (Nat.cast_nonneg _) hAc 2)
    (by positivity) (by positivity)).trans herr
  have hsum : 5 * X^(3*α-2*δ) ≤ X^(3*α-δ) := by
    refine (mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ X^(3*α-2*δ))).trans_eq ?_
    rw [← rpow_add hx₀,show δ+(3*α-2*δ) = 3*α-δ by ring]
  have ht : upperPart A X ⊆ A := filter_subset _ _
  linarith only [energy_remove ht,hle,hlarge,hsum]


theorem divisor_closed_full (hBourgain : Bourgain) {α : ℝ} (ha : 0 < α) (ha' : α < 1) :
  ∃ η ρ : ℝ, 0 < η ∧ 0 < ρ ∧ ∀ᶠ X : ℝ in atTop,
    ∀ S A : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) →
    (∀ U : ℝ, 1 ≤ U → U ≤ X →
      ((S.filter fun n : ℕ => (n:ℝ) ≤ U).card : ℝ) ≤ U^α * X^η) →
    A ⊆ S →
    (∀ n ∈ A, √X < (n:ℝ) → ∃ d : ℕ, d ∣ n ∧
      √X*X^(-η) < (d:ℝ) ∧ (d:ℝ) ≤ √X) →
    V07.energy A ≤ X ^ (3*α-ρ) := by
  let t := min α (1-α)
  have ht : 0 < t := lt_min ha (sub_pos.mpr ha')
  have h₁ : t ≤ α := min_le_left _ _
  have h₂ : t ≤ 1-α := min_le_right _ _
  obtain ⟨η,ρ,he,hr,h⟩ := divisor_closed_uniform hBourgain ht (by linarith only [h₁,h₂])
  refine ⟨η,ρ,he,hr,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with X hX hx
  intro S A hpos hc hs hA hdiv
  apply hX α h₁ (by linarith only [h₂]) S A hpos hc hs hA
  have heq : X^((1:ℝ)/2-η) = √X*X^(-η) := by
    rw [sub_eq_add_neg,rpow_add hx,sqrt_eq_rpow]
  rw [← Real.sqrt_eq_rpow,heq]
  exact hdiv

end ShellAnalysis.Paper2
