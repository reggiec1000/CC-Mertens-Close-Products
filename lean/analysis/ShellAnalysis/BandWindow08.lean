import ShellAnalysis.BandPairs08

/-! # Paper 1, §4.1. The two orientations and the diagonal -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real ShellAnalysis.V07

theorem sum_pair_mean (S : Finset ℕ) (f g : ℕ → ℕ → ℝ)
    (h : ∀ n ∈ S, ∀ m ∈ S, f n m ≤ (g n m + g m n)/2) :
    ∑ n ∈ S, ∑ m ∈ S, f n m ≤ ∑ n ∈ S, ∑ m ∈ S, g n m := by
  refine (sum_le_sum fun n hn => sum_le_sum fun m hm => h n hn m hm).trans_eq ?_
  have hswap : (∑ n ∈ S, ∑ m ∈ S, g m n) = ∑ n ∈ S, ∑ m ∈ S, g n m := sum_comm
  simp only [← sum_div, sum_add_distrib, hswap]
  ring

/-- Charge the reciprocal weight to the first integer only. -/
def windowCharge (ps : Finset ℕ) (r : ℕ) (D : ℝ) (n m : ℕ) : ℝ :=
  if |(n:ℝ) - m| ≤ D then (r.factorial:ℝ) * bandCoefficient ps 1 r n else 0

theorem charge_nonneg (ps : Finset ℕ) (r : ℕ) (D : ℝ) (n m : ℕ) :
    0 ≤ windowCharge ps r D n m := by
  unfold windowCharge
  split
  · exact mul_nonneg (Nat.cast_nonneg _) (bandCoefficient_nonneg _ zero_le_one _ _)
  · exact le_rfl

private theorem window_row (S : Finset ℕ) {D : ℝ} (hD : 0 ≤ D)
    {n : ℕ} (hn : n ∈ S) (w : ℝ) :
    (∑ m ∈ S, if |(n:ℝ) - m| ≤ D then w else 0) =
      w + w * ((neighbours S D n).card:ℝ) := by
  let U := S.filter (fun m : ℕ => |(n:ℝ) - m| ≤ D)
  have hu : n ∈ U := mem_filter.mpr ⟨hn,by simpa using hD⟩
  have he : neighbours S D n = U.erase n := by
    ext m
    simp only [neighbours, U, mem_erase, mem_filter]
    tauto
  rw [← sum_filter, sum_const, nsmul_eq_mul, he]
  have hc : (U.card:ℝ) = (U.erase n).card + (1:ℝ) := by
    exact_mod_cast (card_erase_add_one hu).symm
  change (U.card:ℝ) * w = _
  rw [hc]
  ring

theorem window_sum (ps : Finset ℕ) (r : ℕ) {D : ℝ} (hD : 0 ≤ D) :
    (∑ n ∈ bandProducts ps r, ∑ m ∈ bandProducts ps r, windowCharge ps r D n m) =
      (r.factorial:ℝ) * ((∑ p ∈ ps, 1 / (p:ℝ))^r + nearbyWeight ps r D) := by
  rw [← bandCoefficient_mass, nearbyWeight, ← sum_add_distrib, mul_sum]
  refine sum_congr rfl fun n hn => ?_
  unfold windowCharge
  rw [window_row _ hD hn]
  ring

theorem product_bounds {ps : Finset ℕ} {r n : ℕ} {P : ℝ}
    (hp : ∀ p ∈ ps, Nat.Prime p ∧ (p:ℝ) ≤ P) (hn : n ∈ bandProducts ps r) :
    0 < (n:ℝ) ∧ (n:ℝ) ≤ P^r := by
  obtain ⟨p,h,rfl⟩ := mem_image.mp hn
  have he (i : Fin r) := hp (p i) (Fintype.mem_piFinset.mp h i)
  rw [Nat.cast_prod]
  refine ⟨prod_pos fun i _ => Nat.cast_pos.mpr (he i).1.pos,?_⟩
  calc
    _ ≤ ∏ _ : Fin r, P := prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => (he i).2
    _ = _ := by simp

theorem product_distance {T D : ℝ} {n m : ℕ} (ht : 0 < T)
    (hn : 0 < (n:ℝ) ∧ (n:ℝ) ≤ T * D) (hm : 0 < (m:ℝ) ∧ (m:ℝ) ≤ T * D)
    (hlog : |log (n:ℝ) - log (m:ℝ)| ≤ 1/T) : |(n:ℝ) - m| ≤ D := by
  apply abs_sub_le_iff.mpr
  exact ⟨Localization.gap ht hn.1 hm.1 hn.2 ((le_abs_self _).trans hlog),
    Localization.gap ht hm.1 hn.1 hm.2
      ((le_abs_self _).trans ((abs_sub_comm _ _).trans_le hlog))⟩

end ShellAnalysis.V08
