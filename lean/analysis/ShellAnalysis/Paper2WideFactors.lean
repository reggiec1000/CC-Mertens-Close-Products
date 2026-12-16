import ShellAnalysis.Paper2Factors
import ShellAnalysis.Paper2Energy
import ShellAnalysis.Paper2Products

/-! # Paper 2, §4. Divisor counts for a variable lower exponent

Dividing by d maps the multiples injectively to a shorter initial
interval. The exponent β in Theorem 1 can be fixed at any common
lower bound t for the counting exponents. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real Finset V07

variable {S : Finset ℕ} {X α δ t : ℝ}

theorem divisor_count_wide (hx : 1 ≤ X) (hal : t ≤ α)
    (hclosed : ∀ n ∈ S, ∀ d : ℕ, d ∣ n → d ∈ S)
    (hs : sizes S X α δ) (d : ℕ) (hd : 1 ≤ d) :
    (((band S X δ).filter fun b => d ∣ b).card:ℝ) ≤
      X^(α/2+δ) * (d:ℝ)^(-t) := by
  let L := X^(1/2:ℝ)
  have hx' := zero_lt_one.trans_le hx
  have hd' : 1 ≤ (d:ℝ) := Nat.one_le_cast.mpr hd
  have hp := zero_lt_one.trans_le hd'
  have hL : 0 < L := by unfold L; positivity
  have hLX : L ≤ X := (rpow_le_rpow_of_exponent_le hx (by norm_num :
    (1:ℝ)/2 ≤ 1)).trans_eq (rpow_one _)
  let T := (band S X δ).filter fun b => d ∣ b
  have hb (b : ℕ) (h : b ∈ T) : b ∈ S ∧ (b:ℝ) ≤ L ∧ d ∣ b := by
    obtain ⟨hb,hdb⟩ := mem_filter.mp h
    obtain ⟨hb,_⟩ := mem_filter.mp hb
    exact ⟨(mem_filter.mp hb).1,(mem_filter.mp hb).2,hdb⟩
  by_cases hu : (d:ℝ) ≤ L
  · have hcard : T.card ≤ (below S (L/d)).card := by
      apply card_le_card_of_injOn (fun b => b/d)
      · intro b h
        obtain ⟨hb',hle,hdb⟩ := hb b h
        refine mem_filter.mpr ⟨hclosed b hb' _ (quotient_factor hdb),?_⟩
        rw [le_div_iff₀ hp, ← Nat.cast_mul, Nat.div_mul_cancel hdb]
        exact hle
      · intro b h c hc heq
        exact (Nat.div_mul_cancel (hb b h).2.2).symm.trans
          ((congrArg (fun x => x*d) heq).trans (Nat.div_mul_cancel (hb c hc).2.2))
    refine (Nat.cast_le.mpr hcard).trans ((hs (L/d) ((one_le_div hp).mpr hu)
      ((div_le_self hL.le hd').trans hLX)).trans ?_)
    calc
      _ = X^(α/2+δ) * (d:ℝ)^(-α) := by
        unfold L
        rw [Real.div_rpow (by positivity) hp.le, ← Real.rpow_mul hx'.le,
          Real.rpow_add hx', Real.rpow_neg hp.le, show ((1:ℝ)/2)*α = α/2 by ring]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le hd'
        (by linarith)) (by positivity)
  · have hempty : T = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b h
      have hl := (mem_filter.mp (mem_filter.mp h).1).2
      have hp' : 0 < b := Nat.cast_pos.mp ((by positivity :
        0 < X^((1:ℝ)/2-δ)).trans hl)
      exact hu ((Nat.cast_le.mpr (Nat.le_of_dvd hp' (hb b h).2.2)).trans (hb b h).2.1)
    change (T.card:ℝ) ≤ _
    rw [hempty,card_empty,Nat.cast_zero]
    positivity


theorem small_product_wide (hx : 1 ≤ X) (B C : Finset ℕ)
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

end ShellAnalysis.Paper2
