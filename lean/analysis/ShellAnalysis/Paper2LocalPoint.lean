import ShellAnalysis.Paper2LocalSplit

/-! # Paper 2, §5. Cauchy–Schwarz over the crossing rows

There are at most τ(q) choices of g. One use of Cauchy–Schwarz over
the pairs (g,u) costs τ(q) times the number of possible u. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Finset V08
open scoped Classical

variable {X A B P E : ℝ} {x z : ℕ × ℕ}

private theorem crossing_active (hx : x ∈ arcSet A) (hz : z ∈ crossingRows A B P x.1) :
    x ∈ activeArcs A z.1 z.2 := by
  have he := (mem_filter.mp hz).2.1
  have hg : 0 < z.1 := (mem_smoothNumbers.mp (mem_product.mp (mem_filter.mp hz).1).1).1
  have hq := Nat.zero_lt_of_lt (mem_arcSet.mp hx).2.2.1
  have hc := Nat.coprime_div_gcd_div_gcd (m := z.1*z.2) (n := x.1)
    (Nat.gcd_pos_of_pos_right _ hq)
  have hd := Nat.gcd_dvd_right (z.1*z.2) x.1
  rw [he] at hd
  rw [he,Nat.mul_div_cancel_left _ hg] at hc
  exact mem_filter.mpr ⟨hx,hd,hc⟩

private theorem crossing_card (hx : x ∈ arcSet A) (ht : (x.1.divisors.card:ℝ) ≤ E) :
    ((crossingRows A B P x.1).card:ℝ) ≤ E * (localU B P).card := by
  have hs : crossingRows A B P x.1 ⊆ x.1.divisors ×ˢ localU B P := by
    intro z hz
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr
      ⟨(mem_filter.mp (crossing_active hx hz)).2.1,(Nat.zero_lt_of_lt
        (mem_arcSet.mp hx).2.2.1).ne'⟩,(mem_product.mp (mem_filter.mp hz).1).2⟩
  refine (Nat.cast_le.mpr (card_le_card hs)).trans ?_
  rw [card_product,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _)

theorem trigPoly_norm (D : Finset ℕ) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) (v : ℝ) :
    ‖trigPoly D c v‖ ≤ D.card := by
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ D, (1:ℝ) := sum_le_sum fun n _ => by
      simpa [norm_mul,Complex.norm_exp,Complex.mul_re] using hc n
    _ = _ := by simp

theorem local_point (hx : x ∈ arcSet A) (hp : 1 ≤ P) (hb : 1/64 ≤ B)
    (ht : (x.1.divisors.card:ℝ) ≤ E) (X : ℝ) {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1)
    (v : ℝ) :
    ‖trigPoly (smoothNumbers X P) c v‖^2 ≤ 2*(E * psi B P)^2 +
      2*(E * (localU B P).card) * ∑ z ∈ localPairs A B P,
        if x ∈ activeArcs A z.1 z.2 then ‖rowPoly X P c z v‖^2 else 0 := by
  have hq := Nat.zero_lt_of_lt (mem_arcSet.mp hx).2.2.1
  let S := crossingRows A B P x.1
  let f (z : ℕ × ℕ) := rowPoly X P c z v
  have hu := (trigPoly_norm (unhit X P B x.1) hc v).trans
    (Nat.cast_le.mpr (local_unhit_card hq))
  rw [Nat.cast_mul] at hu
  have h₁ := hu.trans (mul_le_mul_of_nonneg_right ht (Nat.cast_nonneg _))
  have hs := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun z => ‖f z‖)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one] at hs
  have h₂ := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le S f) 2).trans hs
  have h₃ : (∑ z ∈ S, ‖f z‖^2) ≤ ∑ z ∈ localPairs A B P,
      if x ∈ activeArcs A z.1 z.2 then ‖f z‖^2 else 0 := by
    calc
      _ = ∑ z ∈ S, if x ∈ activeArcs A z.1 z.2 then ‖f z‖^2 else 0 :=
        sum_congr rfl fun z hz => (ite_eq_left (crossing_active hx hz)).symm
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun z _ _ => by
        split <;> positivity
  rw [local_split hq (mem_arcSet.mp hx).2.1 hp hb]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2).trans ?_
  have hcard := crossing_card (B := B) (P := P) hx ht
  have h₄ := h₂.trans (mul_le_mul hcard h₃
    (sum_nonneg fun _ _ => sq_nonneg _) ((Nat.cast_nonneg _).trans hcard))
  change (‖trigPoly (unhit X P B x.1) c v‖ + ‖∑ z ∈ S, f z‖)^2 ≤ _
  have h₅ := pow_le_pow_left₀ (norm_nonneg _) h₁ 2
  linarith only [h₅,h₄,sq_nonneg (‖trigPoly (unhit X P B x.1) c v‖ - ‖∑ z ∈ S, f z‖)]

end ShellAnalysis.Paper2
