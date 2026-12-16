import ShellAnalysis.JointCount08
import ShellAnalysis.JointExpand08

/-! # Paper 1, §6.2. Equal products and the Fourier window

For a fixed product, Cauchy–Schwarz costs one factorial per band.
The same bound works for both ends of an unequal pair after averaging
over orientations. This avoids replacing the separate factorials by
the factorial of the total order. -/
noncomputable section
namespace ShellAnalysis.V08
open Finset Real V07

variable {n : ℕ} {ps : Fin n → Finset ℕ}

theorem joint_fibre (r : Fin n → ℕ) (β : ℕ → ℂ)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j))) (N : ℕ) :
    ‖jointAmplitude ps r β N‖^2 ≤
      (∏ i, ((r i).factorial:ℝ)) *
        ∑ p ∈ jointTuples ps r with jointProd p = N, ‖jointWeight β p‖^2 := by
  let S := (jointTuples ps r).filter fun p => jointProd p = N
  have hc := sum_mul_sq_le_sq_mul_sq S (fun _ => (1:ℝ)) (fun p => ‖jointWeight β p‖)
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hc
  have hn : (S.card:ℝ) ≤ ∏ i, ((r i).factorial:ℝ) := by
    rw [← Nat.cast_prod]
    exact Nat.cast_le.mpr (joint_count r hp hd N)
  unfold jointAmplitude
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans
    (hc.trans (mul_le_mul_of_nonneg_right hn (sum_nonneg fun _ _ => sq_nonneg _)))

/-- Retain an arbitrary nonnegative charge depending only on the product. -/
theorem joint_charged (r : Fin n → ℕ) (β : ℕ → ℂ)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j)))
    (w : ℕ → ℝ) (hw : ∀ N, 0 ≤ w N) :
    (∑ N ∈ jointSupport ps r, ‖jointAmplitude ps r β N‖^2 * w N) ≤
      (∏ i, ((r i).factorial:ℝ)) *
        ∑ p ∈ jointTuples ps r, ‖jointWeight β p‖^2 * w (jointProd p) := by
  have hmem : ∀ p ∈ jointTuples ps r, jointProd p ∈ jointSupport ps r :=
    fun _ h => mem_image_of_mem _ h
  rw [← sum_fiberwise_of_maps_to hmem, mul_sum]
  apply sum_le_sum
  intro N _
  refine (mul_le_mul_of_nonneg_right (joint_fibre r β hp hd N) (hw N)).trans_eq ?_
  rw [mul_assoc, sum_mul]
  congr 1
  exact sum_congr rfl fun p h => by rw [(mem_filter.mp h).2]

theorem joint_diagonal (r : Fin n → ℕ) (β : ℕ → ℂ)
    (hp : ∀ i, ∀ p ∈ ps i, Nat.Prime p)
    (hd : Pairwise (fun i j => Disjoint (ps i) (ps j))) :
    (∑ N ∈ jointSupport ps r, ‖jointAmplitude ps r β N‖^2) ≤
      ∏ i, ((r i).factorial:ℝ)*(∑ p ∈ ps i, ‖β p‖^2/(p:ℝ))^(r i) := by
  have h := joint_charged r β hp hd (fun _ => 1) (fun _ => zero_le_one)
  simpa only [mul_one, joint_mass, prod_mul_distrib] using h

theorem joint_window {T D : ℝ} (S : Finset ℕ) (f : ℕ → ℂ)
    (hnear : ∀ N ∈ S, ∀ M ∈ S, |log (N:ℝ)-log (M:ℝ)| ≤ 1/T → |(N:ℝ)-M| ≤ D) :
    (∑ N ∈ S, ∑ M ∈ S,
      if |log (N:ℝ)-log (M:ℝ)| ≤ 1/T then ‖f N‖ * ‖f M‖ else 0) ≤
      (∑ N ∈ S, ‖f N‖^2) + ∑ N ∈ S, ‖f N‖^2 * ((neighbours S D N).card:ℝ) := by
  let g (N M : ℕ) := if M = N ∨ M ∈ neighbours S D N then ‖f N‖^2 else 0
  have hg (N M : ℕ) : 0 ≤ g N M := by unfold g; split <;> positivity
  refine (sum_pair_mean S _ g ?_).trans_eq ?_
  · intro N hN M hM
    split
    · next h =>
      have ha := hnear N hN M hM h
      have hb : |(M:ℝ)-N| ≤ D := (abs_sub_comm _ _).trans_le ha
      have h₁ : M = N ∨ M ∈ neighbours S D N :=
        or_iff_not_imp_left.mpr (fun he => mem_filter.mpr ⟨hM,he,ha⟩)
      have h₂ : N = M ∨ N ∈ neighbours S D M :=
        or_iff_not_imp_left.mpr (fun he => mem_filter.mpr ⟨hN,he,hb⟩)
      rw [show g N M = ‖f N‖^2 from ite_eq_left h₁, show g M N = ‖f M‖^2 from ite_eq_left h₂]
      nlinarith only [sq_nonneg (‖f N‖ - ‖f M‖)]
    · exact div_nonneg (add_nonneg (hg N M) (hg M N)) (by norm_num)
  · rw [← sum_add_distrib]
    refine sum_congr rfl fun N hN => ?_
    have he : S.filter (fun M => M = N ∨ M ∈ neighbours S D N) =
        insert N (neighbours S D N) := by
      ext M
      simp only [neighbours,mem_filter,mem_insert]
      grind
    have hnot : N ∉ neighbours S D N := by simp [neighbours]
    unfold g
    rw [← sum_filter, he, sum_insert hnot, sum_const,nsmul_eq_mul,mul_comm]

end ShellAnalysis.V08
