import ShellAnalysis.Paper2LocalSum
import ShellAnalysis.Paper2LocalIntegral
import ShellAnalysis.Paper2LocalOverlap
import ShellAnalysis.Paper2LocalRadius
import ShellAnalysis.Paper2LocalLimit

/-! # Paper 2, §5. The cost of a crossing row

Reduce the centers modulo one, bound their overlap, and apply Parseval
on a whole number of periods. Two factors of P+64 suffice, even when
a dilated interval wraps around the circle more than once. -/
noncomputable section
namespace ShellAnalysis.Paper2
open Real V08 Finset

variable {X A B R P E α : ℝ} {g u : ℕ}

private theorem local_cofactor_count (hx : 0 < X) (ha : 1 ≤ A) (hr : A ≤ R)
    (hb : B = X/(A*R)) (hy : A*R ≤ X^2) (hg : 0 < g) (hu : B ≤ (u:ℝ))
    (hc : ∀ U : ℝ, 0 < U → U ≤ X^2 → (psi U P:ℝ) ≤ U^α*E) :
    ((localD X P (g*u)).card:ℝ) ≤ (A*R/g)^α*E := by
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have hg₁ : 1 ≤ (g:ℝ) := Nat.one_le_cast.mpr hg
  have hg₀ := zero_lt_one.trans_le hg₁
  have hu₀ : 0 < (u:ℝ) := lt_of_lt_of_le (by rw [hb]; positivity) hu
  have hp := Nat.mul_pos hg (Nat.cast_pos.mp hu₀)
  have hm : X ≤ A*R/g*((g*u:ℕ):ℝ) := by
    rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ hg₀.ne',mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hb.symm.le.trans hu)
  exact (Nat.cast_le.mpr (card_le_card (localD_subset hp hm (P := P)))).trans
    (hc _ (by positivity) ((div_le_self (by positivity) hg₁).trans hy))

theorem local_row_bound (hx : 0 < X) (ha : 1 ≤ A) (hr : A ≤ R)
    (hb : B = X/(A*R)) (hy : A*R ≤ X^2) (hp : 1 ≤ P) (he : P+64 ≤ E)
    (hg : g ∈ smoothNumbers A P) (hu : u ∈ localU B P)
    (hψ : ∀ U : ℝ, 0 < U → U ≤ X^2 → (psi U P:ℝ) ≤ U^α*E)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    rowMass X P A (2*R/(A*X)) c (g,u) ≤
      (100*E^3*(A*R)^α/B) * (g:ℝ)^(-α) := by
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have hb₀ : 0 < B := by rw [hb]; positivity
  have he₀ : 0 < E := by linarith only [hp,he]
  have hg' := mem_smoothNumbers.mp hg
  obtain ⟨hu',hub⟩ := mem_filter.mp hu
  have hsu := mem_smoothNumbers.mp hu'
  have hg₀ : 0 < g := hg'.1
  have hu₀ : 0 < u := hsu.1
  have hgm : 0 < (g:ℝ) := Nat.cast_pos.mpr hg₀
  have hm := Nat.mul_pos hg₀ hu₀
  have hh : 0 ≤ 2*R/(A*X) := by positivity
  have hd := local_radius hx ha hr hb hp hg₀ hg'.2.1 hsu.2.1
  have hD := local_cofactor_count hx ha hr hb hy hg₀ hub hψ
  have hw : 1 ≤ 2*E := by linarith only [hp,he]
  have hscale := hd.1.trans (mul_le_mul_of_nonneg_left he (by norm_num))
  have hover := hd.2.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left he (by norm_num)) hgm.le)
  have hi := local_arcs_integral (M := (g:ℝ)*(5*E)) (activeArcs A g u) (localD X P (g*u))
    (fun d => c (g*u*d)) (fun _ => hc _) hm hh (by positivity) hw hscale
    (fun t => (local_overlap ha hg₀ hu₀ (mul_nonneg hh (Nat.cast_nonneg _)) t).trans hover)
  refine hi.trans ?_
  calc
    _ ≤ (g:ℝ)*(5*E)*(10*(2*E))*((A*R/g)^α*E)/((g:ℝ)*B) := by
      rw [Nat.cast_mul]
      refine div_le_div₀ (by positivity) ?_ (by positivity) (mul_le_mul_of_nonneg_left hub hgm.le)
      exact mul_le_mul_of_nonneg_left hD (by positivity)
    _ = _ := by
      rw [Real.div_rpow (by positivity) hgm.le,Real.rpow_neg hgm.le]
      field_simp
      ring

theorem local_rows_total (hh : LocalInputs X P α E) (ha : 1 ≤ A) (hr : A ≤ R)
    (hb : B = X/(A*R)) (hax : A ≤ X) (hy : A*R ≤ X^2)
    {c : ℕ → ℂ} (hc : ∀ n, ‖c n‖ ≤ 1) :
    (∑ z ∈ localPairs A B P, rowMass X P A (2*R/(A*X)) c z) ≤
      (localU B P).card * (100*E^4*(A*R)^α/B) := by
  obtain ⟨hx,hp,_,_,he,hep,_,_,hψ,hw⟩ := hh
  have hx₁ : 1 ≤ X := by linarith only [hx]
  have hx₀ := zero_lt_one.trans_le hx₁
  have ha₀ := zero_lt_one.trans_le ha
  have hr₀ := ha₀.trans_le hr
  have hb₀ : 0 < B := by rw [hb]; positivity
  have he₀ := zero_lt_one.trans_le he
  have hs : smoothNumbers A P ⊆ smoothNumbers (X^2) P := by
    rw [← smooth_filter (hax.trans (show X ≤ X^2 by
      rw [sq]; exact le_mul_of_one_le_right hx₀.le hx₁))]
    exact filter_subset _ _
  have hg := (sum_le_sum_of_subset_of_nonneg hs (f := fun n : ℕ => (n:ℝ)^(-α))
    (fun n _ _ => Real.rpow_nonneg (Nat.cast_nonneg n) (-α))).trans hw
  let K := 100*E^3*(A*R)^α/B
  have hk : 0 ≤ K := by unfold K; positivity
  rw [localPairs,sum_product]
  calc
    _ ≤ ∑ g ∈ smoothNumbers A P, ∑ _u ∈ localU B P, K * (g:ℝ)^(-α) :=
      sum_le_sum fun _ hg' => sum_le_sum fun _ hu =>
        local_row_bound hx₀ ha hr hb hy hp hep hg' hu hψ hc
    _ = (localU B P).card * (K * ∑ g ∈ smoothNumbers A P, (g:ℝ)^(-α)) := by
      simp only [sum_const,nsmul_eq_mul,← mul_sum]
    _ ≤ (localU B P).card * (K * E) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hg hk) (Nat.cast_nonneg _)
    _ = _ := by unfold K; ring

end ShellAnalysis.Paper2
