import ShellAnalysis.Paper2Energy
import ShellAnalysis.Paper2Factors
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! # Paper 2, Theorem 2 in the range used by Paper 1

We keep a common slack δ instead of taking a sequence of counterexamples.
If either factor is small, the cube of the number of products suffices.
Otherwise Theorem 1 applies with one fixed choice of its three parameters.
-/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Filter Finset V07

variable {S A : Finset ℕ} {X α δ : ℝ}

private theorem small_product (hx : 1 ≤ X) (B C : Finset ℕ)
    (hs : (B.card:ℝ)*C.card ≤ X^(α-4*δ)) (hd : 0 < δ) :
    energy (products B C) ≤ X^(3*α-2*δ) := by
  have h : ((products B C).card:ℝ) ≤ (B.card:ℝ)*C.card := by
    rw [← Nat.cast_mul, ← card_product]
    exact Nat.cast_le.mpr card_image_le
  refine (energy_le_cube _).trans ((pow_le_pow_left₀
    (Nat.cast_nonneg _) (h.trans hs) 3).trans ?_)
  rw [← Real.rpow_mul_natCast (zero_le_one.trans hx)]
  apply Real.rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith

private theorem band_energy (hprod : ProductEstimate) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1/1000 ∧ ∀ᶠ X : ℝ in atTop,
    ∀ α : ℝ, 1/3 ≤ α → α ≤ 2/3 → ∀ S : Finset ℕ,
    (∀ n ∈ S, 1 ≤ n ∧ (n:ℝ) ≤ X) →
    (∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S) → sizes S X α δ →
    energy (products (band S X δ) (below S (X^((1:ℝ)/2+δ)))) ≤ X^(3*α-2*δ) := by
  obtain ⟨η,ρ,he,hr,hp⟩ := hprod
  obtain ⟨N₀,hN₀⟩ := eventually_atTop.mp hp
  let δ := min (1/1000 : ℝ) (min (η/200) (ρ/200))
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ ≤ 1/1000 := min_le_left _ _
  have he' : δ ≤ η/200 := (min_le_right _ _).trans (min_le_left _ _)
  have hr' : δ ≤ ρ/200 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨δ,hd,hd',?_⟩
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/8)).eventually_ge_atTop N₀] with X hx hbase
  intro α ha ha' S hpos hclosed hs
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
    refine (hs _ h1 h2).trans ?_
    rw [← Real.rpow_mul hx₀.le, ← Real.rpow_add hx₀]
    apply rpow_le_rpow_of_exponent_le hx
    nlinarith [mul_le_mul_of_nonneg_right hu (show 0 ≤ α by linarith)]
  have hN : N ≤ X^(α/2+2*δ) :=
    (Nat.cast_le.mpr (card_le_card (filter_subset _ _))).trans
      (hsize (1/2) (by norm_num) (by linarith))
  have hH : H ≤ X^(α/2+2*δ) := hsize _ (by positivity) le_rfl
  by_cases hnl : X^(α/2-6*δ) ≤ N
  case neg =>
    apply small_product hx B C _ hd
    refine (mul_le_mul (le_of_not_ge hnl) hH hH₀ (by positivity)).trans_eq ?_
    rw [← rpow_add hx₀]
    congr 1
    ring
  by_cases hhl : X^(α/2-6*δ) ≤ H
  case neg =>
    apply small_product hx B C _ hd
    refine (mul_le_mul hN (le_of_not_ge hhl) hH₀ (by positivity)).trans_eq ?_
    rw [← rpow_add hx₀]
    congr 1
    ring
  have hnl' : X^(1/8:ℝ) ≤ N :=
    (rpow_le_rpow_of_exponent_le hx (by linarith : (1:ℝ)/8 ≤ α/2-6*δ)).trans hnl
  have h8 : X ≤ N^(8:ℝ) := by
    refine le_trans ?_ (rpow_le_rpow (by positivity) hnl' (by norm_num : (0:ℝ) ≤ 8))
    rw [← rpow_mul hx₀.le, show ((1:ℝ)/8)*8 = 1 by norm_num, rpow_one]
  have hB (n : ℕ) (hn : n ∈ B) :
      N^((1:ℝ)+1/8) ≤ (n:ℝ) ∧ (n:ℝ) ≤ N^(8:ℝ) := by
    obtain ⟨hn',hl⟩ := mem_filter.mp hn
    refine ⟨?_,(hpos n (mem_filter.mp hn').1).2.trans h8⟩
    refine (rpow_le_rpow hN₀' hN (by norm_num : (0:ℝ) ≤ 1+1/8)).trans
      (le_trans ?_ hl.le)
    rw [← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have hC : N^(1/8:ℝ) ≤ H := by
    refine (rpow_le_rpow hN₀' hN (by norm_num : (0:ℝ) ≤ 1/8)).trans (le_trans ?_ hhl)
    rw [← rpow_mul hx₀.le]
    exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have hC' (n : ℕ) (hn : n ∈ C) : 1 ≤ n ∧ (n:ℝ) ≤ N^(8:ℝ) :=
    let h := hpos n (mem_filter.mp hn).1
    ⟨h.1,h.2.trans h8⟩
  have hη : X^(α/2+δ) ≤ N^((1:ℝ)+η) := by
    rw [rpow_add ((one_le_rpow hx (by norm_num : (0:ℝ) ≤ 1/8)).trans hnl' |>
      zero_lt_one.trans_le),rpow_one]
    refine le_trans ?_ (mul_le_mul hnl (rpow_le_rpow (by positivity) hnl' he.le)
      (by positivity) hN₀')
    rw [← rpow_mul hx₀.le, ← rpow_add hx₀]
    exact rpow_le_rpow_of_exponent_le hx (by linarith)
  have hmul (d : ℕ) (h1 : 1 ≤ d) (_ : (d:ℝ) ≤ N^(8:ℝ)) :
      ((B.filter fun b => d ∣ b).card:ℝ) ≤ N^((1:ℝ)+η) * (d:ℝ)^(-(1:ℝ)/3) :=
    (divisor_count hx ha hclosed hs d h1).trans
      (mul_le_mul_of_nonneg_right hη (by positivity))
  have hbound := hN₀ N (hbase.trans hnl') B C rfl hB hC hC' hmul
  have hsave : N^(-ρ) ≤ (X^(1/8:ℝ))^(-ρ) :=
    rpow_le_rpow_of_nonpos (by positivity) hnl' (by linarith)
  refine hbound.trans ((mul_le_mul (pow_le_pow_left₀ (mul_nonneg hN₀' hH₀)
    (mul_le_mul hN hH hH₀ (by positivity)) 3) hsave (by positivity) (by positivity)).trans ?_)
  rw [← rpow_add hx₀, ← rpow_mul_natCast hx₀.le, ← rpow_mul hx₀.le, ← rpow_add hx₀]
  apply rpow_le_rpow_of_exponent_le hx
  push_cast
  linarith


/-- Uniform divisor-closed conclusion in the range needed for Corollary 3.
The sole hypothesis is an instance of Paper 2's product-set theorem. -/
theorem divisor_closed (hprod : ProductEstimate) : DivisorClosed := by
  obtain ⟨δ,hd,hd',hband⟩ := band_energy hprod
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
    linarith
  have hle := (mul_le_mul hsmall (pow_le_pow_left₀ (Nat.cast_nonneg _) hAc 2)
    (by positivity) (by positivity)).trans herr
  have hsum : 5 * X^(3*α-2*δ) ≤ X^(3*α-δ) := by
    refine (mul_le_mul_of_nonneg_right h5 (by positivity : 0 ≤ X^(3*α-2*δ))).trans_eq ?_
    rw [← rpow_add hx₀,show δ+(3*α-2*δ) = 3*α-δ by ring]
  have ht : upperPart A X ⊆ A := filter_subset _ _
  linarith only [energy_remove ht,hle,hlarge,hsum]

end ShellAnalysis.Paper2
